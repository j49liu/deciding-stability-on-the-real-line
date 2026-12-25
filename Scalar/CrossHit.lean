import Scalar.CrossScale
import Scalar.CrossSyntax

/-!
# A hit below level one for every true witness

First solve the nested sine equations with final coordinate zero.
The next coordinate then gives the extra accuracy needed in the
penalty even when its Lipschitz bound grows with the parameter.
-/

namespace Scalar.Cross
open Real

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}

private theorem hit_path (hD : 5 ≤ D) (y : Slots ι → ℝ) (hy : 100 ≤ y none)
    (hs : ∀ i, sin (y i) = 0) (hb : ∀ i, |y i| ≤ y none) :
    ∃ t, (∀ i, |path ι D t i - y i| ≤ 1/2) ∧ Nest.step D (len ι) t = 0 := by
  let X := Function.extend rank y (fun _ => 0)
  have he (i : Slots ι) : X (rank i) = y i := rank_inj.extend_apply _ _ _
  have h0 : X 0 = y none := he none
  have hs' (j : ℕ) (hj : j < len ι) : sin (X j) = 0 := by
    obtain ⟨i,rfl⟩ := rank_exists j hj
    rw [he,hs]
  have hb' (j : ℕ) (hj : j < len ι) : |X j| ≤ X 0 := by
    obtain ⟨i,rfl⟩ := rank_exists j hj
    rw [h0,he]
    exact hb i
  obtain ⟨t,ht,hu⟩ := Nest.hit hD (show 0 < len ι from Nat.zero_lt_succ _) X
    (hy.trans_eq h0.symm) hs' hb'
  exact ⟨t,fun i => by simpa only [he,path] using ht (rank i) (rank_lt i),hu⟩

theorem low_hit (s : Scale F D L) (k : ι → ℕ) (hk : F e (Penalty.lattice k) = 0) :
    ∃ t : ℝ, (∀ i, |path ι D t i - point (index L e k) k i| ≤ 1/2) ∧
      height F D L e t < 1 := by
  let y := point (index L e k) k
  have hlow : score F e (pack L y) ≤ 1/4 := low_point hk L
  obtain ⟨he,hb⟩ := box s.large (hlow.trans (by norm_num))
  have hs (i : Slots ι) : sin (y i) = 0 := by
    cases i with
    | none => simp [y,point,mul_comm π,sin_nat_mul_pi]
    | some i => exact Penalty.sin_lattice k i
  have hL := s.large
  have hT : 3 * (L:ℝ) ≤ y none := by
    change 3 * (L:ℝ) ≤ π * (index L e k : ℝ)
    have h : (L:ℝ) ≤ index L e k := by
      exact_mod_cast (show L ≤ index L e k by unfold index; omega)
    exact mul_le_mul pi_gt_three.le h (Nat.cast_nonneg _) pi_pos.le
  obtain ⟨t,ht,hu⟩ := hit_path s.degree y (by linarith) hs hb
  have hclose : |t - y none| ≤ 1/2 := ht none
  have hy := (abs_le.mp hclose).1
  have hLt : (L:ℝ) ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hb' (i : Slots ι) : |path ι D t i| ≤ 4*t := by
    linarith [abs_sub_abs_le_abs_sub (path ι D t i) (y i),ht i,hb i]
  have hsin := sin_bound ht₀ hb' (by rw [hu, abs_zero]; positivity)
  have hdist (i : Slots ι) : |path ι D t i - y i| ≤ 8 / t^D * t :=
    (Nest.sin_close (hs i) ((ht i).trans (by norm_num))).trans (hsin i)
  have hsize : (L:ℝ) ≤ 4*t := by linarith
  have hg := s.growth t hLt e (by linarith) _ _
    (pack_bound hsize hb') (pack_bound hsize (fun i => (hb i).trans (by linarith)))
    t ht₀.le (pack_dist (by positivity) hdist)
  have hq : t / (4*t) = 1/4 := by field_simp
  refine ⟨t,ht,?_⟩
  rw [height,hu]
  linarith [(abs_le.mp hg).2]

end Scalar.Cross
