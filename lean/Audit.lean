import SecondTerm
import Lean.Util.CollectAxioms

/-! This audit checks the six selected modules only. -/
open Lean Elab Command

#print SecondTerm.Growth.count
#print SecondTerm.Growth.Rate
#print SecondTerm.Growth.Expansion
#print SecondTerm.ModelValue
#print SecondTerm.MainClaim
#check SecondTerm.Encoding.displacement
#check SecondTerm.RateProof.rate_exists
#check SecondTerm.Strip.spectral_formula
#check SecondTerm.Weights.peak_limit
#check SecondTerm.Tilt.density_limit
#check SecondTerm.Sign.beta_positive
#print axioms SecondTerm.Weights.peak_limit
#print axioms SecondTerm.Sign.beta_positive

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut witnesses : Array Name := #[]
  let mut used : Array Name := #[]
  for m in env.header.modules, d in env.header.moduleData do
    if (`SecondTerm).isPrefixOf m.module then
      modules := modules + 1
      logInfo m!"Checking declarations in {m.module}"
      for name in d.constNames do
        let some ci := env.find? name | throwError "Missing declaration: {name}"
        if ci.isAxiom then throwError "Local axiom: {name}"
        if ci.type.isConstOf ``SecondTerm.MainClaim then
          witnesses := witnesses.push name
        if ci.isTheorem then
          theorems := theorems + 1
          for ax in ← collectAxioms name do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "Unexpected axiom {ax} in {name}"
            unless used.contains ax do used := used.push ax
  unless modules == 6 && theorems != 0 do throwError "Expected all local modules"
  logInfo m!"Local modules: {modules}. Theorem declarations, including generated ones: {theorems}."
  logInfo m!"Local axiom declarations: 0. Axioms used transitively by theorems: {used}."
  logInfo m!"Local declarations with exact type SecondTerm.MainClaim: {witnesses}."
  logInfo "Verified the selected modules. This excerpt includes the statement of MainClaim only."
