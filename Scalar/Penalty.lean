import Scalar.PenaltyGrowth
import Scalar.PenaltyPolynomial

/-!
# Penalty encoding a finite-fold Diophantine representation

This proves the multivariate input to the curve construction of Section 5
using an ordinary polynomial with finitely many witnesses per accepted pair.
No powers of two or corresponding exponential residuals are needed. The
squares in the lift enforce nonnegativity of every rounded coordinate.
-/

noncomputable section

namespace Scalar
namespace Penalty

open Real

variable {ι : Type} [Fintype ι]

/-- Penalize the polynomial and sine residuals, together with the distance
of the first coordinate from 3, an integer approximation of π. -/
def value (K d : ℕ) (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Option ι → ℝ) : ℝ :=
  (X none - 3)^2 + (weight K d e (lift X) * F e (lift X))^2 +
    ∑ i, (weight K d e (lift X) * sin (lift X i))^2

private theorem weight_sine (K d : ℕ) : SineRing (weight (ι := ι) K d) := by
  have hsum : SineRing (fun _ (X : ι → ℝ) => ∑ i, X i ^ 2) :=
    SineRing.sum (F := fun i _ (X : ι → ℝ) => X i ^ 2) Finset.univ
      (fun i _ => (SineRing.coord i).pow 2)
  have hsize : SineRing (size (ι := ι)) := by
    change SineRing (fun e (X : ι → ℝ) => 5 + e + 2 * ∑ i, X i ^ 2)
    simpa using ((SineRing.const 5).add SineRing.param).add
      ((SineRing.const 2).mul hsum)
  exact (SineRing.natCast K).mul (hsize.pow d)

theorem value_sine {F : ℕ → (Option ι → ℝ) → ℝ} (hF : SineRing F) (K d : ℕ) :
    SineRing (value K d F) := by
  have hl : ∀ i, SineRing (fun _ (X : Option ι → ℝ) => lift X i) := by
    intro i
    cases i with
    | none => exact SineRing.coord none
    | some i => exact (SineRing.coord (some i)).pow 2
  have hw := (weight_sine (ι := Option ι) K d).subst
    (g := fun i _ X => lift X i) hl
  have hf := hF.subst (g := fun i _ X => lift X i) hl
  have h₀ : SineRing (fun _ (X : Option ι → ℝ) => X none - 3) := by
    simpa using (SineRing.coord (ι := Option ι) none).sub (SineRing.const 3)
  exact ((h₀.pow 2).add ((hw.mul hf).pow 2)).add
    (SineRing.sum (F := fun i e X => (weight K d e (lift X) * sin (lift X i))^2)
      Finset.univ (fun i _ => (hw.mul (hl i).sin).pow 2))

variable {K d : ℕ} {F : ℕ → (Option ι → ℝ) → ℝ} {e : ℕ} {X : Option ι → ℝ}

theorem nonneg (K d : ℕ) (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Option ι → ℝ) :
    0 ≤ value K d F e X := by
  unfold value
  positivity

theorem away_zero (h : X none = 0) : 1 < value K d F e X := by
  unfold value
  rw [h]
  have ht : 0 ≤ ∑ i, (weight K d e (lift X) * sin (lift X i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [sq_nonneg (weight K d e (lift X) * F e (lift X))]

theorem at_witness {k : ι → ℕ} (h : F e (lattice k) = 0) :
    value K d F e (witness k) ≤ 1/4 := by
  simp only [value, lift_witness, witness, h, sin_lattice, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Finset.sum_const_zero]
  nlinarith [pi_lt_d2, pi_gt_three]

/-- The weighted test bounds both the norm of the original argument and
the residual at an exact lattice point. -/
theorem extract {C : ℝ} (hc : 0 < C) (hl : PolyLip F C d) (hK : 2*C + 1 < (K : ℝ))
    (h : value K d F e X ≤ 1) :
    ∃ k, |F e (lattice k)| < 1 ∧ ‖X‖ ≤ ‖lattice k‖ + 3 := by
  let B := weight K d e (lift X)
  have hb : 1 ≤ B := weight_lower (by linarith) _ _ _
  have hb' : 0 < B := by linarith
  have hs : 0 ≤ ∑ i, (B * sin (lift X i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  change (X none - 3)^2 + (B * F e (lift X))^2 + ∑ i, (B * sin (lift X i))^2 ≤ 1 at h
  have hx : (X none - 3)^2 ≤ 1 := by linarith [sq_nonneg (B * F e (lift X))]
  have hf : (B * F e (lift X))^2 ≤ 1 := by linarith [sq_nonneg (X none - 3)]
  have hi (i : Option ι) : (B * sin (lift X i))^2 ≤ 1 := by
    have hs' : (B * sin (lift X i))^2 ≤ ∑ j, (B * sin (lift X j))^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (B * sin (lift X j))) (Finset.mem_univ _)
    linarith [sq_nonneg (B * F e (lift X)),sq_nonneg (X none - 3)]
  obtain ⟨k,hk⟩ := near_lattice X hb' hx hi
  refine ⟨k,small_at_lattice hc hl hK hf hk,?_⟩
  have hd : ‖lift X - lattice k‖ ≤ 2 := hk.trans (div_le_self (by norm_num) hb)
  have hn := norm_le_norm_add_norm_sub (lattice k) (lift X)
  rw [norm_sub_rev] at hn
  linarith [norm_le_lift X]

end Penalty

open Penalty

/-- Given finite individual witness fibers, the arithmetic encoding yields
a sine-polynomial penalty satisfying all assumptions of the curve argument. -/
theorem penalty_of_polynomial {m : ℕ} (U : ℕ → ℕ → Prop)
    (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (hrep : ∀ e n, U e n ↔ ∃ w, penaltyEval P e n w = 0)
    (hfin : ∀ e n, Set.Finite {w | penaltyEval P e n w = 0}) :
    ∃ D : PenaltyData U (none : Option (Option (Fin m))), SineRing D.H := by
  obtain ⟨a,F,hF,hf⟩ := homogenized_residual P
  obtain ⟨C,hc,d,hl⟩ := hF.polynomial_lipschitz
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C + 1)
  have hv := value_sine hF K d
  have hex (e : ℕ) (X : Option (Option (Fin m)) → ℝ) (h : value K d F e X ≤ 1) :
      ∃ k, residual P e k = 0 ∧ ‖X‖ ≤ ‖lattice k‖ + 3 := by
    obtain ⟨k,h₁,h₂⟩ := Penalty.extract hc hl hK h
    rw [hf] at h₁
    exact ⟨k,int_gap a h₁,h₂⟩
  refine ⟨{
    H := value K d F
    hnonneg := nonneg K d F
    hzero := fun _ _ h => away_zero h
    hempty := ?_
    hfinite := ?_
    hlarge := ?_
    hana := fun e X => hv.analytic e X (Set.mem_univ _)
    hbound := hv.polynomial_lipschitz
  },hv⟩
  · intro e he X
    by_contra! h
    obtain ⟨k,hk,_⟩ := hex e X h
    exact he (k none) ((hrep _ _).mpr ⟨fun i => k (some i),hk⟩)
  · intro e he
    have hf₀ := finite_residual hrep hfin e he
    obtain ⟨B,hB⟩ := (hf₀.image (fun k => ‖lattice k‖ + 3)).bddAbove
    refine ⟨B,?_⟩
    intro X h
    obtain ⟨k,hk,hx⟩ := hex e X h
    exact hx.trans (hB ⟨k,hk,rfl⟩)
  · intro e n hn
    obtain ⟨w,hw⟩ := (hrep e n).mp hn
    refine ⟨witness (code n w),at_witness ?_,witness_norm (code n w) none⟩
    rw [hf,show residual P e (code n w) = 0 from hw,Int.cast_zero,mul_zero]

end Scalar
