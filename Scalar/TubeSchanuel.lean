import Scalar.Tube
import Scalar.ChartTests
import Scalar.Recurrence

/-! # Uniform tube and recurrence certificates under Schanuel's conjecture -/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic

def systemChecks (sc : Schanuel) : TubeChecks := checks (identities sc).some (chartTests sc)

@[simp] theorem systemChecks_good (sc : Schanuel) (w : List ℝ) :
    (systemChecks sc).Good w ↔ Asymptotic.Good w.get := Iff.rfl

private theorem transport_good {n d : ℕ} (h : n = d) (x : Ang n) (y : Ang d)
    (he : List.ofFn x = List.ofFn y) : Good x ↔ Good y := by
  subst n
  rw [List.ofFn_injective he]

@[simp] theorem systemChecks_angles (sc : Schanuel) {d : ℕ} (c : Ang d) :
    (systemChecks sc).Good (List.ofFn c) ↔ Good c :=
  transport_good List.length_ofFn _ _ (List.ofFn_get _)

theorem residual_centers (sc : Schanuel) (d : ℕ) :
    ∀ᶠ c : Ang d in residual (Ang d), (systemChecks sc).Good (List.ofFn c) := by
  simpa only [systemChecks_angles] using good_residual d

theorem recurrence (sc : Schanuel) :
    ∃ p : List (List ℕ) × RBox → Prop, REPred p ∧
      ∀ s W, (p (sysCode s,W) → Visits s W) ∧
        (∀ w, Admissible s w → PrefixGood (systemChecks sc) s w → inBox w W → p (sysCode s,W)) :=
  visit_search (systemChecks sc)

end Scalar.Tail.Tubes
