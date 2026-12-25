import Mathlib

/-!
# Uniform visits of a linear flow to an open set of the torus

We apply Fourier uniqueness to the distance to the complete orbit. Compactness
then gives one finite list of positive visiting times valid for all initial phases.
The torus is normalized to period one.
-/
noncomputable section
open MeasureTheory Set UnitAddTorus Real
namespace Scalar.Tail

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

def line (v : ι → ℝ) (t : ℝ) : UnitAddTorus ι := fun i => ↑(t * v i)

omit [Fintype ι] in
theorem line_add (v : ι → ℝ) (s t : ℝ) : line v (s+t) = line v s + line v t := by
  ext i
  simp [line, add_mul]

def Nonresonant (v : ι → ℝ) : Prop :=
  ∀ n : ι → ℤ, n ≠ 0 → ∑ i, (n i : ℝ) * v i ≠ 0

private theorem prod_translate (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem half_turn {v : ι → ℝ} (h : Nonresonant v) {n : ι → ℤ} (hn : n ≠ 0) :
    ∃ t, mFourier n (line v t) = -1 := by
  let s := ∑ i, (n i : ℝ) * v i
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast h n hn
  refine ⟨1/(2*s), ?_⟩
  simp only [mFourier, ContinuousMap.coe_mk, line, fourier_coe_apply, ← Complex.exp_sum]
  rw [← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  calc
    _ = (2 * (π:ℂ) * Complex.I / (2 * s)) * ∑ i, (n i : ℂ) * (v i : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [show ∑ i, (n i : ℂ) * (v i : ℂ) = (s : ℂ) by simp [s]]
      field_simp

private theorem coeff_zero {v : ι → ℝ} (h : Nonresonant v)
    {f : C(UnitAddTorus ι, ℂ)} (hf : ∀ x t, f (x + line v t) = f x)
    {n : ι → ℤ} (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
  obtain ⟨t,ht⟩ := half_turn h (neg_ne_zero.mpr hn)
  let g (x : UnitAddTorus ι) := mFourier (-n) x * f x
  have hg : ∀ x, g (x + line v t) = -g x := by
    intro x
    simp only [g, prod_translate, hf, ht]
    ring
  have he := integral_add_right_eq_self (μ := volume) g (line v t)
  simp only [hg, integral_neg] at he
  change (∫ x, g x) = 0
  exact neg_eq_self.mp he

theorem invariant_constant {v : ι → ℝ} (h : Nonresonant v)
    {f : C(UnitAddTorus ι, ℂ)} (hf : ∀ x t, f (x + line v t) = f x)
    (x : UnitAddTorus ι) : f x = mFourierCoeff f 0 := by
  have hs := hasSum_single (f := mFourierCoeff f) 0 (fun _ hn => coeff_zero h hf hn)
  have he := hasSum_mFourier_series_apply_of_summable hs.summable x
  have h0 := he.unique (hasSum_single 0 fun n hn => by rw [coeff_zero h hf hn, zero_smul])
  simpa [mFourier_zero] using h0

theorem dense_line {v : ι → ℝ} (h : Nonresonant v) : DenseRange (line v) := by
  let S := range (line v)
  have hs : S.Nonempty := range_nonempty _
  let f : C(UnitAddTorus ι, ℂ) :=
    ⟨fun x => Metric.infDist x S, Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt S)⟩
  have hf : ∀ x t, f (x + line v t) = f x := by
    intro x t
    apply congrArg Complex.ofReal
    apply le_antisymm
    · refine (Metric.le_infDist hs).mpr ?_
      rintro _ ⟨s,rfl⟩
      have hm : line v (s+t) ∈ S := mem_range_self _
      simpa [line_add] using Metric.infDist_le_dist_of_mem (x := x + line v t) hm
    · refine (Metric.le_infDist hs).mpr ?_
      rintro _ ⟨s,rfl⟩
      have hm : line v (s-t) ∈ S := mem_range_self _
      have he : line v (s-t) + line v t = line v s := by rw [← line_add, sub_add_cancel]
      simpa [← he] using Metric.infDist_le_dist_of_mem (x := x) hm
  intro x
  have he := (invariant_constant h hf x).trans (invariant_constant h hf (line v 0)).symm
  rw [Metric.mem_closure_iff_infDist_zero hs]
  exact (Complex.ofReal_injective he).trans (Metric.infDist_zero_of_mem (mem_range_self _))

omit [Fintype ι] in
theorem continuous_line (v : ι → ℝ) : Continuous (line v) := by
  unfold line
  fun_prop

set_option maxHeartbeats 600000 in
/-- Every offset has a positive visiting time on the same finite rational list.
The same positive error margin works for all offsets. -/
theorem uniform_visits {v : ι → ℝ} (h : Nonresonant v)
    {Z : Set (UnitAddTorus ι)} (ho : IsOpen Z) (hz : Z.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Finset ℚ, (∀ t ∈ T, 0 < t) ∧
      ∀ a : UnitAddTorus ι, ∃ t ∈ T, Metric.closedBall (a + line v t) r ⊆ Z := by
  classical
  obtain ⟨z,hz⟩ := hz
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho z hz
  let W (t : ℚ) := {a : UnitAddTorus ι | dist (a + line v t) z < δ/2}
  have hw : ∀ t, IsOpen (W t) := fun _ => isOpen_lt (by fun_prop) continuous_const
  have hc : (univ : Set (UnitAddTorus ι)) ⊆ ⋃ t, W t := by
    intro a _
    have hd := (dense_line h).comp Rat.denseRange_cast (continuous_line v)
    obtain ⟨t,ht⟩ := hd.exists_dist_lt (z - a) (by positivity : 0 < δ/2)
    refine mem_iUnion.mpr ⟨t, ?_⟩
    change dist (a + line v t) z < δ/2
    have he := dist_add_right (z - a) (line v (t:ℝ)) a
    rw [sub_add_cancel] at he
    rw [dist_comm, add_comm, he]
    exact ht
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover W hw hc
  obtain ⟨b,hb⟩ := S.finite_toSet.bddBelow
  let u := 1 - b
  refine ⟨δ/2, by positivity, S.image (fun t => t+u), ?_, ?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    have : b ≤ s := hb hs
    unfold u
    linarith
  · intro a
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hS (mem_univ (a + line v u)))
    obtain ⟨hs,hwin⟩ := mem_iUnion.mp ht
    refine ⟨t+u, Finset.mem_image.mpr ⟨t,hs,rfl⟩, fun x hx => hball ?_⟩
    have hh : dist (a + line v (↑(t+u) : ℝ)) z < δ/2 := by
      rw [Rat.cast_add, add_comm (t:ℝ), line_add, ← add_assoc]
      exact hwin
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt
      (Metric.mem_closedBall.mp hx) hh).trans_eq (add_halves δ))

end Scalar.Tail
