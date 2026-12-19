# The second-order growth rate of 123-avoiding permutations with bounded adjacent differences

**Zhuoran Li** · Research preprint · December 19, 2026

[Paper (PDF)](paper/second-order.pdf) · [LaTeX source](paper/second-order.tex) · [Selected Lean proofs](lean/SecondTerm.lean) · [Audit](lean/Audit.lean)

Let $a_{n,m}$ count permutations of length $n$ with no increasing subsequence of length three and with every adjacent absolute difference at most $m$. For each positive integer $m$, set $\rho_m=\lim_{n\to\infty}a_{n,m}^{1/n}$. The paper proves

$$
\rho_m = 4 - \frac{16\pi^2}{m^2} + \frac{32\pi^2\beta}{m^{5/2}} + o(m^{-5/2}),\qquad 0<\beta<\infty.
$$

The coefficient is a Brownian expectation. Let $B,G$ be independent two-sided standard Brownian motions. Set $R(t)=2\max_{s\text{ between }0\text{ and }t}G(s)-G(t)$ and $Y_\pm(t)=-R(t)-R(t\pm1)+B(t\pm1)-B(t)$. Then

$$
\beta=-\frac12\,\mathbb E\Big[\sup_{t\in\mathbb R}\big(Y_+(t)+Y_-(t)\big)\Big].
$$

The two terms must be evaluated at the same time. Section 8 uses that constraint to prove strict positivity.

## What is included

This first release contains the paper and **six independently checked Lean modules**. The source for the entire proof is outside this release.

| Topic | Public Lean source |
| --- | --- |
| Permutation encoding and inverse | [Encoding](lean/SecondTerm/Encoding.lean), [Bijection](lean/SecondTerm/Bijection.lean) |
| Discrete Pitman transform | [Pitman](lean/SecondTerm/Pitman.lean) |
| Deterministic estimates for adjacent jumps | [Local](lean/SecondTerm/Local.lean) |
| Finite count, growth rate and strip spectrum | [Bounds](lean/SecondTerm/Bounds.lean#L34) |
| Peak weights, tilted laws, strictness argument and statement of the main theorem | [SecondTerm](lean/SecondTerm.lean) |

The [public verification log](verification/Selected-check.txt) covers these six modules. In this excerpt `MainClaim` is a proposition and `Sign.beta_positive` states its probabilistic hypotheses explicitly.

The [full verification log](verification/Full-check.txt) records a separate 22-module build. The full development proves `SecondTerm.second_order : SecondTerm.MainClaim` without hypotheses. Its audit reports no added axioms, only `propext`, `Classical.choice` and `Quot.sound` in transitive dependencies. Both logs include source hashes and kernel replay. The public subset alone cannot replay the final theorem.

## Checking the public subset

The Lean version is 4.34.1. The [Lake configuration](lean/lakefile.toml) pins mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the repository root, with elan and Git installed, run

```sh
cd lean
lake update
lake exe cache get
lake build SecondTerm
lake env lean -DwarningAsError=true Audit.lean
```

For a clean build and kernel replay on Windows, use PowerShell 7 in `lean/` with the pinned dependencies already compiled. The recorded run used [recheck.ps1](lean/recheck.ps1).

```powershell
$target = Join-Path $env:TEMP ("second-term-" + [guid]::NewGuid().ToString("N"))
$leanBin = Split-Path (elan which lean) -Parent
./recheck.ps1 -LeanBin $leanBin -Packages .lake/packages -BuildDir $target
```

## Manuscript

The paper uses the AMS `amsart` class. Build it with `tectonic paper/second-order.tex` or run pdfLaTeX twice in `paper/`.

OpenAI Codex assisted with the mathematical argument, Lean proofs, verification and manuscript preparation. The full development draws on mathlib, ATLAS, BrownianMotion and KolmogorovExtension4. This preprint has not undergone independent peer review. Kernel checking does not establish priority.

