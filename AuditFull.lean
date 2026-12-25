import Scalar
import Scalar.Verified
#print axioms Scalar.complex_schanuel
#print axioms Scalar.closed_zero_decidable
#print axioms Scalar.Verified.compact
#print axioms Scalar.Verified.classification
#print axioms Scalar.Verified.five_half
#print axioms Scalar.Verified.analytic_decisions
#print axioms Scalar.Verified.leading
#print axioms Scalar.Verified.radius
#print axioms Scalar.Verified.analytic_basin
#print axioms Scalar.Verified.degree
#print axioms Scalar.Verified.analytic_recognition
#print axioms Scalar.Verified.finite_extension
#print axioms Scalar.Verified.eventual_sign
#print axioms Scalar.Verified.local_germ
#print axioms Scalar.Verified.isolated_stability
#print axioms Scalar.Verified.flat_stability
#print axioms Scalar.Verified.rational_relations
#print axioms Scalar.Verified.equivalences
#print axioms Scalar.Verified.multivariate_identity
#print axioms Scalar.Verified.supplied_membership
#print axioms Scalar.Verified.supplied_endpoints

/- Cover private lemmas and auxiliaries as well as the named results. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Scalar).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      let deps ← collectAxioms name
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {name} from {mod}"
      declarations := declarations + 1
  logInfo m!"Checked {declarations} declarations in {modules} Scalar modules"
