import SeparableBounds

/-!
Axiom audit of the whole library: fails if any declaration of `SeparableBounds`
depends on an axiom other than Lean's three standard ones.
Run with `lake env lean scripts/Audit.lean` after `lake build`.
-/

open Lean Elab Command

run_cmd liftCoreM do
  let env ← getEnv
  let ok := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut thms := 0
  let mut all := 0
  for (n, c) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless (`SeparableBounds).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    all := all + 1
    if c matches .thmInfo _ then unless n.isInternalDetail do thms := thms + 1
    if c matches .axiomInfo _ then throwError "axiom declared: {n}"
    let bad := (← collectAxioms n).filter (!ok.contains ·)
    unless bad.isEmpty do throwError "{n} depends on {bad}"
  logInfo m!"{all} declarations checked, {thms} of them named theorems; standard axioms only"
