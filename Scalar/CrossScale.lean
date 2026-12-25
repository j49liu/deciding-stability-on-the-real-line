import Scalar.CrossPath
import Scalar.NestExpand

/-! The final sine varies faster than the penalty involving the earlier
coordinates. One scale works uniformly in the integer parameter. -/
noncomputable section
namespace Scalar.Cross
open Real Filter Nest

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}

structure Scale (F : ℕ → (Option ι → ℝ) → ℝ) (D L : ℕ) : Prop where
  degree : 5 ≤ D
  large : 100 ≤ (L:ℝ)
  power : ∀ t : ℝ, L ≤ t → 8 / t^D * t ≤ 1/4
  growth : ∀ (t : ℝ), L ≤ t → ∀ (e : ℕ), e ≤ 2*t →
    ∀ (X Y : Space ι → ℝ), ‖X‖ ≤ 4*t → ‖Y‖ ≤ 4*t → ∀ r : ℝ, 0 ≤ r →
    ‖X-Y‖ ≤ 8 / t^D * r → |score F e X - score F e Y| ≤ r / (4*t)
  expansion : ∀ v : ℝ, L ≤ v → ∀ (w : ℝ) (m : ℕ), |v-w| ≤ 2 →
    (∀ i < m, |step D i v - step D i w| ≤ 1) →
    (∀ i ≤ m, |step D i v| ≤ 10*v) →
    ∀ i < m, |step D i v - step D i w| ≤ 8 / v^D * |step D m v - step D m w|

theorem exists_scale (hF : SineRing F) : ∃ D L, Scale F D L := by
  obtain ⟨C,hC,d,h⟩ := score_lip hF
  let D := d+5
  have hD : 5 ≤ D := by unfold D; omega
  obtain ⟨B,hB⟩ := eventually_atTop.1 (expand hD)
  obtain ⟨L,hL⟩ := exists_nat_ge (max B (max 100 (32*C*11^d)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  refine ⟨D,L,hD,h₂,?_,?_,fun v hv => hB v (h₁.trans hv)⟩
  · intro t ht
    have ht₀ : 1 ≤ t := by linarith
    have ht₁ : 0 < t := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have ht₂ : t^2 ≤ t^D := pow_le_pow_right₀ ht₀ (by omega)
    nlinarith
  · intro t ht e he X Y hx hy r hr hxy
    have ht₀ : 1 ≤ t := by linarith
    have ht₁ : 0 < t := by linarith
    refine (h e X Y).trans ?_
    have ht₂ : 1 + (e:ℝ) + ‖X‖ + ‖Y‖ ≤ 11*t := by linarith
    calc
      _ ≤ C * (11*t)^d * (8 / t^D * r) := by gcongr
      _ ≤ r / (4*t) := by
        rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, ← mul_div_assoc,
          div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_pow]
        have ha : 32*C*11^d*t ≤ t^5 := calc
          _ ≤ t*t := by gcongr; exact h₃.trans ht
          _ = t^2 := by ring
          _ ≤ _ := pow_le_pow_right₀ ht₀ (by decide)
        rw [show D = d+5 from rfl, pow_add]
        linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ r*t^d by positivity)]

theorem pack_bound {x : Slots ι → ℝ} {b : ℝ} (hL : (L:ℝ) ≤ b)
    (h : ∀ i, |x i| ≤ b) : ‖pack L x‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg ((Nat.cast_nonneg L).trans hL)).2 ?_
  rintro (_|i)
  · simpa [pack,Real.norm_eq_abs]
  · exact (Real.norm_eq_abs _).trans_le (h i)

theorem pack_dist {x y : Slots ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |x i-y i| ≤ b) : ‖pack L x-pack L y‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).2 ?_
  rintro (_|i)
  · simpa [pack] using hb
  · exact (Real.norm_eq_abs _).trans_le (h i)

/-- A bounded next coordinate controls the distance to the lattice. -/
theorem sin_bound {t : ℝ} (ht : 0 < t)
    (hb : ∀ i, |path ι D t i| ≤ 4*t) (hu : |step D (len ι) t| ≤ 4*t)
    (i : Slots ι) : 2 * |sin (path ι D t i)| ≤ 8 / t^D * t := by
  have hs : |step D (rank i).succ t| ≤ 4*t := by
    rcases (Nat.succ_le_of_lt (rank_lt i)).eq_or_lt with h|h
    · rw [h]; exact hu
    · obtain ⟨j,hj⟩ := rank_exists _ h
      rw [← hj]
      exact hb j
  rw [step, abs_mul, abs_of_pos (by positivity : 0 < t^D)] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold path
  linarith

theorem round_nat {v : ℝ} (hv : -1 ≤ v) (hs : 2 * |sin v| ≤ 1/4) :
    ∃ a : ℕ, |v-π*a| ≤ 2 * |sin v| := by
  obtain ⟨n, hn⟩ := round_sin v
  have hn₀ : 0 ≤ n := by
    by_contra! h
    have hh : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [(abs_le.mp hn).2,pi_gt_three]
  exact ⟨n.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn₀, mul_comm π]; exact hn⟩

end Scalar.Cross
