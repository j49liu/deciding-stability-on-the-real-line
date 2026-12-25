import Scalar.BasinSupplied
import Scalar.Oracle
import Scalar.Arithmetic
import Scalar.Relations
import Scalar.TailResults
import Scalar.AnalyticResults
import Scalar.AnalyticRecognition
import Scalar.EquilibriumCount

/-! Main results with both external arithmetic proofs included. -/
namespace Scalar.Verified
open scoped Computability

theorem rational_relations : Relations.Procedure := complex_schanuel.rational_relations

theorem compact : CompactTests := complex_schanuel.compactTests

/-- The matching upper bound for membership in the five-equilibrium class. -/
theorem five_half :
    CompleteFor PiOne FiveSink (fun a => (1 / 2 : ℝ) ∈ Basin a.field) := by
  obtain ⟨_,h,-⟩ := five_encoding
  exact h.half_complete complex_schanuel.compactFailures

theorem classification :
    CompleteFor PiTwo Expr.Valid (fun a => LS a.field) ∧
    CompleteFor SigmaTwo Expr.Valid (fun a => LAS a.field) ∧
    CompleteFor SigmaTwo Expr.Valid (fun a => Isolated a.field) ∧
    CompleteFor PiOne Expr.Valid (fun a => GAS a.field) ∧
    CompleteFor PiOne Expr.AnalyticInput (fun a => GAS a.field) ∧
    CompleteFor PiOne FastEntire (fun a => GAS a.field) ∧
    CompleteFor PiOne BoundedSink (fun a => (1 / 2 : ℝ) ∈ Basin a.field) :=
  complex_schanuel.classification

theorem analytic_decisions :
    Solves Expr.AnalyticInput (fun a => Isolated a.field) ∧
    Solves Expr.AnalyticInput (fun a => LS a.field) ∧
    Solves Expr.AnalyticInput (fun a => LAS a.field) :=
  complex_schanuel.analytic_decisions

theorem analytic_recognition : Solves Expr.Regular Expr.AnalyticInput :=
  complex_schanuel.analytic_recognition

theorem finite_extension : Solves Expr.Regular Recognition.Finite :=
  complex_schanuel.finite_extension

theorem leading : LeadingRoutine Expr.AnalyticInput := complex_schanuel.leading

theorem radius :
    RationalProcedure (fun a => a.AnalyticInput ∧ Isolated a.field) (fun a r =>
      0 < r ∧ (∀ x : ℝ, x ≠ 0 → |x| ≤ r → a.field x ≠ 0) ∧
      (LAS a.field → Set.Icc (-r) r ⊆ Basin a.field)) :=
  complex_schanuel.radius

theorem analytic_basin :
    let P := fun a : Expr => a.AnalyticInput ∧ LAS a.field
    InnerRoutine P ∧ BasinEnumeration P ∧ MembershipRoutine P ∧ EndpointRoutine P :=
  complex_schanuel.analytic_basin

open Endpoint in
theorem degree :
    (∃ c, Approximates c ∧ c ≤ᵀ halting) ∧ ∀ c, Approximates c → halting ≤ᵀ c :=
  Endpoint.degree complex_schanuel.compactFailures

theorem eventual_sign : Solves Tail.Promise Tail.Positive :=
  complex_schanuel.eventual_sign

theorem local_germ : Tail.GermDecision := complex_schanuel.local_germ

theorem isolated_stability :
    Solves (fun a => a.Valid ∧ Isolated a.field) (fun a => LS a.field) ∧
    Solves (fun a => a.Valid ∧ Isolated a.field) (fun a => LAS a.field) :=
  complex_schanuel.isolated_stability

theorem flat_stability :
    Solves Tail.flatInput (fun a => LS a.field) ∧ Solves Tail.flatInput (fun a => LAS a.field) :=
  complex_schanuel.flat_stability

theorem equivalences : Oracle.LocalEquivalences := Oracle.equivalences complex_schanuel

open Filter Topology in
theorem multivariate_identity :
    ∃ c : Nat.Partrec.Code, ∀ (a : MExpr) (r : MExpr.Point), a.Defined r →
      ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ ∀ᶠ x in 𝓝 r, a.eval x = 0) :=
  complex_schanuel.multiGerm

open Numeric in
theorem supplied_membership :
    ∃ c : InnerRadius.Input →. ℕ, Partrec c ∧ ∀ a : Expr, a.Valid → ∀ r : QCode,
      InnerRadius a (val r) → ∀ q, ∃ y ∈ c (a.code,r,q), (y = 1 ↔ val q ∈ Basin a.field) :=
  InnerRadius.membership compact

open Numeric Endpoint in
theorem supplied_endpoints :
    ∃ c : (ℕ × QCode × ℕ × ℕ) →. ℕ, Partrec c ∧
      ∀ a : Expr, a.Valid → ∀ r : QCode, InnerRadius a (val r) →
        ∀ d : ℕ, FiniteSide a d → ∀ p,
          ∃ n ∈ c (a.code,r,d,p), |dyadic n p - sideRadius a.field d| ≤ 1 / 2^p :=
  InnerRadius.endpoints compact

end Scalar.Verified
