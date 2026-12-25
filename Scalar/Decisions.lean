import Scalar.ImplicitCertificate
import Scalar.CompactDecision
import Scalar.Results
import Scalar.BasinDegree

/-! Section 3 and the hierarchy upper bounds with one arithmetic input. -/
namespace Scalar
theorem Schanuel.compactTests (sc : Schanuel) : CompactTests :=
  sc.implicitCertificates.compactTests sc

theorem Schanuel.compactFailures (sc : Schanuel) : CompactFailures :=
  sc.implicitCertificates.compactFailures sc

theorem Schanuel.classification (sc : Schanuel) :
    CompleteFor PiTwo Expr.Valid (fun a => LS a.field) ∧
    CompleteFor SigmaTwo Expr.Valid (fun a => LAS a.field) ∧
    CompleteFor SigmaTwo Expr.Valid (fun a => Isolated a.field) ∧
    CompleteFor PiOne Expr.Valid (fun a => GAS a.field) ∧
    CompleteFor PiOne Expr.AnalyticInput (fun a => GAS a.field) ∧
    CompleteFor PiOne FastEntire (fun a => GAS a.field) ∧
    CompleteFor PiOne BoundedSink (fun a => (1 / 2 : ℝ) ∈ Basin a.field) := by
  have h := sc.compactFailures
  exact ⟨ls_complete h,las_complete h,isolation_complete h,gas_complete h,
    gas_analytic_complete h,gas_fast_complete h,half_complete h⟩
end Scalar
