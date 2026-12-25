import Scalar.CrossScale
import Scalar.CrossSyntax

/-! Every low value lies close to the lattice point of an accepted tuple.
The time is rounded together with the other coordinates. This lets us
recover its integer label by the same Lipschitz estimate as the residual. -/
noncomputable section
namespace Scalar.Cross
open Real Nest

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}

def Target (L e : ℕ) (k : ι → ℕ) := point (index L e k) k

theorem path_zero (ι : Type) [Fintype ι] (D : ℕ) (t : ℝ) : path ι D t none = t := rfl

omit [Fintype ι] in
theorem round_slots {x : Slots ι → ℝ} {b : ℝ} (hb : b ≤ 1/4)
    (ht : 0 ≤ x none) (hz : 2 ≤ x (some none)) (hz' : x (some none) ≤ 4)
    (hx : ∀ i, -1 ≤ x (some (some i))) (hs : ∀ i, 2 * |sin (x i)| ≤ b) :
    ∃ (a : ℕ) (k : ι → ℕ), ∀ i, |x i - point a k i| ≤ b := by
  obtain ⟨a,ha⟩ := round_nat (show -1 ≤ x none by linarith) ((hs _).trans hb)
  choose k hk using fun i => round_nat (hx i) ((hs _).trans hb)
  refine ⟨a,k,?_⟩
  rintro (_|(_|i))
  · exact ha.trans (hs _)
  · obtain ⟨n,hn⟩ := round_nat (show -1 ≤ x (some none) by linarith) ((hs _).trans hb)
    have h := abs_le.mp (hn.trans ((hs _).trans hb))
    have hn' : n = 1 := by
      by_contra hh
      rcases Nat.eq_zero_or_pos n with h0|h0
      · rw [h0,Nat.cast_zero,mul_zero] at h
        linarith
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [pi_gt_three, h.1]
    rw [hn',Nat.cast_one,mul_one] at hn
    exact hn.trans (hs _)
  · exact (hk i).trans (hs _)

theorem near_target (s : Scale F D L)
    (hf : ∀ k, |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0)
    {t : ℝ} (ht : height F D L e t ≤ 2) :
    ∃ k, F e (Penalty.lattice k) = 0 ∧
      (∀ i, |path ι D t i - Target L e k i| ≤ 1/4) ∧
      score F e (pack L (path ι D t)) ≤ 1/2 := by
  let x := path ι D t
  let u := step D (len ι) t
  change score F e (pack L x) + u^2 ≤ 2 at ht
  have hp : score F e (pack L x) ≤ 2 := by linarith [sq_nonneg u]
  have hp' := hp.trans (show (2:ℝ) ≤ 3 by norm_num)
  obtain ⟨he,hx⟩ := box s.large hp'
  change (L:ℝ) + e ≤ t at he
  change ∀ i, |x i| ≤ t at hx
  have hL : (L:ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have h₁ : 100 ≤ t := s.large.trans hL
  have ht₀ : 0 < t := by linarith
  have hu : |u| ≤ 4*t := by
    have : u^2 ≤ 2 := by linarith [nonneg F e (pack L x)]
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hz,hz',-,-,hy⟩ := small hp'
  have hs := sin_bound (D := D) (ι := ι) ht₀
    (fun i => (hx i).trans (by linarith)) hu
  have hb := s.power t hL
  obtain ⟨a,k,hk⟩ := round_slots hb (show 0 ≤ x none from ht₀.le) hz hz' hy hs
  let y := point a k
  have hxy : ∀ i, |x i-y i| ≤ 1/4 := fun i => (hk i).trans hb
  have hb' : ∀ i, |y i| ≤ 4*t := by
    intro i
    have h₁ := abs_le.mp (hxy i)
    have h₂ := abs_le.mp (hx i)
    exact abs_le.mpr (by constructor <;> linarith)
  have hs' : |score F e (pack L x) - score F e (pack L y)| ≤ 1/4 := by
    have hLt : (L:ℝ) ≤ 4*t := by linarith
    refine (s.growth t hL e (by linarith [s.large]) _ _
      (pack_bound hLt (fun i => (hx i).trans (by linarith))) (pack_bound hLt hb')
      t ht₀.le (pack_dist (by positivity) hk)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpy : score F e (pack L (point a k)) ≤ 3 := by
    change score F e (pack L y) ≤ 3
    linarith [(abs_le.mp hs').1]
  obtain ⟨ha,hf'⟩ := recover hpy
  have hfk := hf k hf'
  have hlo : score F e (pack L y) ≤ 1/4 := by
    dsimp only [y]; rw [ha]; exact low_point hfk _
  refine ⟨k,hfk,?_,?_⟩
  · unfold Target; rw [← ha]; exact hxy
  · change score F e (pack L x) ≤ 1/2
    linarith [(abs_le.mp hs').2]

end Scalar.Cross
