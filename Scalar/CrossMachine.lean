import Scalar.Encoding

/-!
# A single lattice witness for the first successful computation

A fixed halting input has one first successful bound. Polynomial single-fold
representation then makes the rest of the witness unique. The real residual
preserves this uniqueness and separates nonzero values from zero on the lattice.
-/

namespace Scalar.Cross

open Penalty

theorem unique_machine :
    ∃ (m : ℕ) (F : ℕ → (Option (Option (Fin m)) → ℝ) → ℝ), SineRing F ∧
      (∀ e (k : Option (Fin m) → ℕ), |F e (lattice k)| < 1 → F e (lattice k) = 0) ∧
      (∀ e (k : Option (Fin m) → ℕ), F e (lattice k) = 0 → Machine.First e (k none)) ∧
      (∀ e n, Machine.First e n → ∃ k, F e (lattice k) = 0) ∧
      (∀ e, Set.Subsingleton {k | F e (lattice k) = 0}) := by
  obtain ⟨m, _, P, hp⟩ := OAI.SingleFold.main 2 (by decide)
    {a | Machine.First (a 0) (a 1)} Machine.first_enumerable.vector
  have hrep (e n : ℕ) : Machine.First e n ↔ ∃ w, penaltyEval P e n w = 0 :=
    (hp ![e,n]).1
  have huniq (e n : ℕ) (v w : Fin m → ℕ)
      (hv : penaltyEval P e n v = 0) (hw : penaltyEval P e n w = 0) : v = w :=
    (hp ![e,n]).2 v w hv hw
  obtain ⟨a, F, hF, hr⟩ := homogenized_residual P
  have hz (e : ℕ) (k : Option (Fin m) → ℕ) :
      F e (lattice k) = 0 ↔ Penalty.residual P e k = 0 := by
    rw [hr]
    simp [Real.pi_ne_zero]
  have ht (e : ℕ) (k : Option (Fin m) → ℕ) (h : F e (lattice k) = 0) :
      Machine.First e (k none) :=
    (hrep e (k none)).mpr ⟨fun i => k (some i), (hz e k).mp h⟩
  refine ⟨m, F, hF, ?_, ht, ?_, ?_⟩
  · intro e k h
    rw [hr] at h
    exact (hz e k).mpr (int_gap a h)
  · intro e n hn
    obtain ⟨w, hw⟩ := (hrep e n).mp hn
    exact ⟨code n w, (hz e (code n w)).mpr hw⟩
  · intro e k hk l hl
    have hn := Machine.first_unique (ht e k hk) (ht e l hl)
    have hv := (hz e k).mp hk
    have hw := (hz e l).mp hl
    unfold Penalty.residual at hv hw
    rw [← hn] at hw
    have he := huniq e _ _ _ hv hw
    funext i
    cases i with
    | none => exact hn
    | some j => exact congrFun he j

end Scalar.Cross
