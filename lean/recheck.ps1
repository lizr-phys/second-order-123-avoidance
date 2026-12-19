# Requires PowerShell 7 and an existing precompiled mathlib checkout.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$LeanBin,
    [Parameter(Mandatory)][string]$Packages,
    [Parameter(Mandatory)][string]$BuildDir
)
$ErrorActionPreference = 'Stop'
$binPath = (Resolve-Path -LiteralPath $LeanBin).Path
$depRoot = (Resolve-Path -LiteralPath $Packages).Path
$mathlib = Join-Path $depRoot 'mathlib'
$rev = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
$head = git -C $mathlib rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $head -ne $rev) { throw "Expected mathlib $rev. Found $head." }
if (Test-Path -LiteralPath $BuildDir) { throw 'Choose a new build directory.' }
$build = (New-Item -ItemType Directory -Path $BuildDir).FullName
$depNames = @('mathlib') + @((Get-Content -Raw -LiteralPath (Join-Path $mathlib 'lake-manifest.json') | ConvertFrom-Json).packages.name)
$libs = @($build)
$available = @()
foreach ($name in $depNames) {
    $p = Join-Path (Join-Path $depRoot $name) '.lake/build/lib/lean'
    if (-not (Test-Path -LiteralPath $p)) { continue }
    $available += $name
    $libs += $p
}
$modules = @('SecondTerm/Encoding','SecondTerm/Bijection','SecondTerm/Pitman','SecondTerm/Local','SecondTerm/Bounds','SecondTerm')
New-Item -ItemType Directory -Path (Join-Path $build 'SecondTerm') | Out-Null
foreach ($src in $modules + @('Audit')) {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$src.lean") -Destination (Join-Path $build "$src.lean")
}
$oldPath = $env:PATH
$oldLib = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $build
try {
    $env:PATH = $binPath + ';' + $oldPath
    $env:LEAN_PATH = $libs -join ';'
    $env:LEAN_NUM_THREADS = '4'
    $version = & (Join-Path $binPath 'lean.exe') --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '4\.34\.1,') { throw "Expected Lean 4.34.1. Found $version." }
    "Lean source verification in a clean directory. Started $((Get-Date).ToUniversalTime().ToString('o'))"
    $version
    "mathlib $head"
    "Cached module search path: $($available -join ', ')"
    foreach ($src in $modules + @('Audit')) {
        $arguments = @('-t','0','-DwarningAsError=true')
        if ($src -ne 'Audit') { $arguments += @('-o',"$src.olean") }
        $arguments += "$src.lean"
        "[$((Get-FileHash -LiteralPath "$src.lean" -Algorithm SHA256).Hash)] lean $($arguments -join ' ')"
        & (Join-Path $binPath 'lean.exe') @arguments
        if ($LASTEXITCODE) { throw "Lean rejected $src.lean, exit $LASTEXITCODE" }
        "OK $src.lean"
    }
    'leanchecker --verbose SecondTerm'
    $env:LEAN_NUM_THREADS = '2'
    & (Join-Path $binPath 'leanchecker.exe') --verbose SecondTerm
    if ($LASTEXITCODE) { throw "leanchecker failed, exit $LASTEXITCODE" }
    'OK kernel replay for local modules.'
    'Selected modules only. See verification/Full-check.txt for the separate complete run.'
    "Finished $((Get-Date).ToUniversalTime().ToString('o'))"
}
finally {
    Pop-Location
    $env:PATH = $oldPath
    $env:LEAN_PATH = $oldLib
    $env:LEAN_NUM_THREADS = $oldThreads
}


