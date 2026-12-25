import Scalar.CrossRound
import Scalar.NestRoots

/-! Two small values for the same input round to the same tuple.
The expansion estimate therefore applies on the whole sublevel set. -/
noncomputable section
namespace Scalar.Cross
open Real Nest Filter Topology

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}

theorem low_box (s : Scale F D L) {t : ℝ} (ht : height F D L e t ≤ 2) :
    (L:ℝ) + e ≤ t ∧ (∀ i, |path ι D t i| ≤ t) ∧
    ∀ i ≤ len ι, |step D i t| ≤ 10*t := by
  have h := nonneg F e (pack L (path ι D t))
  unfold height at ht
  have hb := box s.large (show score F e (pack L (path ι D t)) ≤ 3 by
    linarith [sq_nonneg (step D (len ι) t)])
  rw [path_zero] at hb
  have ht' : 100 ≤ t := by linarith [s.large,hb.1,Nat.cast_nonneg (α := ℝ) e]
  refine ⟨hb.1,hb.2, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|hi
  · apply abs_le_of_sq_le_sq _ (by linarith)
    nlinarith
  · obtain ⟨j,rfl⟩ := rank_exists _ hi
    exact (hb.2 j).trans (by linarith)

theorem low_separation (s : Scale F D L)
    (hf : ∀ k, |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0)
    (hu : Set.Subsingleton {k | F e (Penalty.lattice k) = 0})
    {v w : ℝ} (hv : height F D L e v ≤ 2) (hw : height F D L e w ≤ 2) :
    let u := step D (len ι)
    let H := height F D L e
    |v-w| ≤ |u v-u w| ∧ |(H v-u v^2)-(H w-u w^2)| ≤ (1/4)*|u v-u w| := by
  obtain ⟨k,hk,hv',-⟩ := near_target s hf hv
  obtain ⟨l,hl,hw',-⟩ := near_target s hf hw
  have hkl : k = l := hu hk hl
  subst l
  have hclose (i : Slots ι) : |path ι D v i - path ι D w i| ≤ 1 := by
    have h₁ := abs_le.mp (hv' i)
    have h₂ := abs_le.mp (hw' i)
    rw [abs_le]
    constructor <;> linarith
  have hvw : |v-w| ≤ 1 := hclose none
  obtain ⟨he,hb,hv₀⟩ := low_box s hv
  obtain ⟨-,hw₀,-⟩ := low_box s hw
  have hLv : (L:ℝ) ≤ v := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have hv₁ : 100 ≤ v := s.large.trans hLv
  have hv₂ : 0 < v := by linarith
  have hv₃ : (L:ℝ) ≤ 4*v := by linarith
  have hdiff := s.expansion v hLv w (len ι) (hvw.trans (by norm_num))
    (fun i hi => by obtain ⟨j,rfl⟩ := rank_exists _ hi; exact hclose j) hv₀
  let r := |step D (len ι) v - step D (len ι) w|
  have hr : 0 ≤ r := abs_nonneg _
  have hd (i : Slots ι) : |path ι D v i - path ι D w i| ≤ 8 / v^D * r :=
    hdiff _ (rank_lt i)
  have ha : 8 / v^D ≤ 1 := by
    have h := le_mul_of_one_le_right (show 0 ≤ 8 / v^D by positivity)
      (show 1 ≤ v by linarith)
    linarith [s.power v hLv]
  constructor
  · exact (hd none).trans (mul_le_of_le_one_left hr ha)
  · dsimp only [height]
    rw [add_sub_cancel_right,add_sub_cancel_right]
    have hg := s.growth v hLv e (by linarith [s.large])
      (pack L (path ι D v)) (pack L (path ι D w))
      (pack_bound hv₃ fun i => (hb i).trans (by linarith))
      (pack_bound hv₃ fun i => (hw₀ i).trans (by linarith [(abs_le.mp hvw).1]))
      r hr (pack_dist (by positivity) hd)
    refine hg.trans ?_
    change r / (4*v) ≤ 1/4 * r
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem crossings (s : Scale F D L) (hF : SineRing F)
    (hf : ∀ k, |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0)
    (hu : Set.Subsingleton {k | F e (Penalty.lattice k) = 0}) :
    (∀ v, height F D L e v = 1 → deriv (height F D L e) v ≠ 0) ∧
    ∃ b : Finset ℝ, b.card ≤ 2 ∧ ∀ v, height F D L e v = 1 → v ∈ b := by
  have hd := height_diff hF D L e
  apply Nest.roots hd (continuous_step D (len ι))
  · intro t ht
    obtain ⟨k,-,-,hb⟩ := near_target s hf (ht.le.trans (by norm_num))
    unfold height at ht
    by_contra! h
    rw [abs_lt] at h
    nlinarith
  · intro v hv
    have hlt : ∀ᶠ w in 𝓝 v, height F D L e w < 2 :=
      hd.continuous.continuousAt.eventually_lt continuousAt_const (by linarith)
    exact hlt.mono fun _ hw => low_separation s hf hu (hv.le.trans (by norm_num)) hw.le
  · exact fun _ _ hv hw => low_separation s hf hu (hv.le.trans (by norm_num)) (hw.le.trans (by norm_num))

end Scalar.Cross
