import A40

#print UnsolvedTargets.magicStateThreshold
#print axioms A40.target_iff
#print axioms A40.integer_criterion
#print axioms A40.Parity.at_threshold
#print axioms A40.Hull.split
#print axioms A40.Hull.no_gain
#print axioms A40.Hull.prefilter
#print axioms A40.Action.realize
#print axioms A40.finite_criterion
#print axioms A40.coset_criterion
#print axioms A40.Product.no_gain
#print axioms A40.circuit_wins
#print axioms A40.certified
#print axioms A40.Five.totals
#print axioms A40.Five.boundary
#print axioms A40.success_pos
#print axioms A40.coset_pos
#print axioms A40.Blocks.moments
#print axioms A40.Five.polynomials
#print axioms A40.round_bound
#print axioms A40.amplification
#print axioms A40.TwoAxis.criterion
#print axioms A40.measured
#print axioms A40.TwoAxis.transverse
#print axioms A40.entry_criterion
#print axioms A40.no_gain_iff
#print axioms A40.Hull.batch_prefilter
#print axioms A40.Dominance.no_gain
#print axioms A40.Dominance.separated
#print axioms A40.column_bound_iff
#print axioms A40.pauli_bound_iff
#print axioms A40.exponential_growth
#print axioms A40.subexponential_iff
#print axioms A40.HermitianCode.spectrum_law
#print axioms A40.HermitianCode.necessary_norm
#print axioms A40.HermitianCode.Candidates.appendix_exclusions
#print axioms A40.HermitianCode.Isotropic.entry_bound
#print axioms A40.HermitianCode.Isotropic.triples_six
#print axioms A40.HermitianCode.Isotropic.six_difference
#print axioms A40.HermitianCode.Isotropic.overlap_estimate
#print axioms A40.HermitianCode.triple_inequality

/- Physical source predicates need not be kernel axioms. Reject their presence
even if the proof does not use them. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    if (`Theory).isPrefixOf (privateToUserName name) then
      throwError "unexpected source predicate: {name}"
  for name in env.header.moduleNames do
    if (`physics).isPrefixOf name then throwError "unexpected physical import: {name}"
  IO.println "Physical source predicates absent."

/- Include private declarations and generated helpers in every project module. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nDecls := 0
  let mut nTheorems := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`A40).isPrefixOf mod.module do continue
    IO.println s!"auditing {mod.module}"
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if ci.isTheorem then nTheorems := nTheorems + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{n} depends on {ax}"
  if nTheorems == 0 then throwError "No project theorems found"
  IO.println s!"Checked {nDecls} declarations, including {nTheorems} theorems."
