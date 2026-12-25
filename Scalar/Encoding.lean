import Scalar.Computation
import Scalar.Curve
import Scalar.Penalty
import OAI.NumberTheory.SingleFold.Main

/-!
# Encoding effective relations by zeros (Theorem 5.1)

We use polynomial single-fold representation. To encode nonnegative
integers, the proof squares real coordinates before rounding. The
manuscript uses four squares to restrict the arguments of sine further.
-/
namespace Scalar

structure Encodes (U : ℕ → ℕ → Prop) (Q : ℕ → ℝ → ℝ) : Prop where
  ring : SineRing (fun e (x : Unit → ℝ) => Q e (x ()))
  even : ∀ e t, Q e (-t) = Q e t
  empty : ∀ e, (∀ n, ¬U e n) → ∀ t, t^2 < Q e t
  finite : ∀ e, Set.Finite {n | U e n} → Set.Finite {t | Q e t = 0}
  large : ∀ e n, U e n → ∃ t, Real.pi * max 1 (n:ℝ) ≤ t ∧ Q e t = 0

theorem encode_relation {U : ℕ → ℕ → Prop} (h : Enumerable U) :
    ∃ Q, Encodes U Q := by
  obtain ⟨m, _, P, hp⟩ := OAI.SingleFold.main 2 (by decide) {a | U (a 0) (a 1)} h.vector
  have he : ∀ e n, U e n ↔ ∃ w, penaltyEval P e n w = 0 := by
    intro e n
    exact (hp ![e,n]).1
  have hf : ∀ e n, Set.Finite {w | penaltyEval P e n w = 0} := by
    intro e n
    exact Set.Subsingleton.finite fun v hv w hw => (hp ![e,n]).2 v w hv hw
  obtain ⟨p, hs⟩ := penalty_of_polynomial U P he hf
  obtain ⟨Q, hQ, heven, hempty, hfin, hlarge⟩ := p.exists_curve_strong hs
  exact ⟨Q, hQ, heven, hempty, hfin, hlarge⟩

end Scalar
