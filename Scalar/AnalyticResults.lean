import Scalar.AnalyticElimination
import Scalar.AnalyticLeading
import Scalar.BasinFinite
import Scalar.Decisions

/-! Sections 4 and 8 on the full analytic promise. -/
namespace Scalar
open Set

theorem Schanuel.analytic_decisions (sc : Schanuel) :
    Solves Expr.AnalyticInput (fun a => Isolated a.field) ∧
    Solves Expr.AnalyticInput (fun a => LS a.field) ∧
    Solves Expr.AnalyticInput (fun a => LAS a.field) :=
  ⟨sc.analytic_isolation,sc.analytic_local analytic_descent⟩

theorem Schanuel.leading (sc : Schanuel) : LeadingRoutine Expr.AnalyticInput :=
  sc.analytic_leading analytic_descent

theorem Schanuel.radius (sc : Schanuel) :
    RationalProcedure (fun a => a.AnalyticInput ∧ Isolated a.field) (fun a r =>
      0 < r ∧ (∀ x : ℝ, x ≠ 0 → |x| ≤ r → a.field x ≠ 0) ∧
      (LAS a.field → Icc (-r) r ⊆ Basin a.field)) :=
  sc.analytic_radius analytic_descent

theorem Schanuel.analytic_basin (sc : Schanuel) :
    let P := fun a : Expr => a.AnalyticInput ∧ LAS a.field
    InnerRoutine P ∧ BasinEnumeration P ∧ MembershipRoutine P ∧ EndpointRoutine P :=
  sc.leading.basin (fun _ ha => ha) sc.compactTests

end Scalar
