import Scalar.CrossEncoding
import Scalar.CrossGrowth
import Scalar.FiveReduction
import Scalar.Four

/-!
# Counting all equilibria of a field with a bounded basin

The four-equilibrium algorithms and the five-equilibrium obstruction
are independent of the closed-term zero problem. Only the matching
membership upper bound, in Scalar.Verified, uses the compact tests.
-/

namespace Scalar

/-- A computable family realizing the two separated right endpoints.
Each field has the full Taylor series of the linear sink. -/
theorem five_reduction :
    ∃ (a : ℕ → Expr) (R : ℕ → ℝ), Computable (fun e => (a e).code) ∧
      (∀ e, FiveSink (a e)) ∧ FiveGap (fun e => (a e).field) R := by
  obtain ⟨_,h,-⟩ := five_encoding
  exact h.reduction

/-- The threshold counts the origin. All zeros are simple in both classes.
The negative results allow the complete Taylor series at zero as a promise. -/
theorem equilibrium_threshold :
    InnerRoutine FourSink ∧ EndpointRoutine FourSink ∧
    ¬InnerRoutine FiveSink ∧
    ¬EndpointRoutine FiveSink ∧
    (¬RationalProcedure FiveSink (fun a r => |r - sideRadius a.field 0| ≤ 1/4)) ∧
    (¬Solves FiveSink (fun a => (1/2 : ℝ) ∈ Basin a.field)) ∧
    HardFor PiOne FiveSink (fun a => (1/2 : ℝ) ∈ Basin a.field) := by
  obtain ⟨_,h,-⟩ := five_encoding
  exact ⟨FourSink.inner, FourSink.endpoints, h.no_inner, h.no_endpoint,
    h.no_quarter, h.no_half, h.half_hard⟩

end Scalar
