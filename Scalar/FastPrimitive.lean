import Scalar.FastFreeze

/-! A nonzero constant cannot be the limiting derivative of a tame primitive. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Topology

variable {d n : ℕ} {c : Ang d} {h j : ℕ} {F H U : Term d} {i : Fin d}
  {e : Ang n →L[ℝ] Ang d} {q : ℚ}

theorem axis_entries (i : Fin d) (k : Fin d) : axis i k = 0 ∨ axis i k = 1 := by
  by_cases hi : k = i <;> simp [axis,hi]

theorem derivative_constant (hc : Trichotomy c) (hf : Tame c h F)
    {b : ℝ} (hl : ∀ᶠ s : ℝ in 𝓝 0,
      Tendsto (along (turn (axis i)) F) (tube (c+s • axis i)) (𝓝 b)) : b = 0 := by
  have h0 := hl.self_of_nhds
  simp only [zero_smul,add_zero] at h0
  obtain ⟨A,ha,hb,he⟩ := rational_freeze hf {i} (fun k hk => by
    rw [Finset.mem_singleton.mp hk]; exact Bounded.of_tendsto h0)
  obtain ⟨a,hc',haa,hlim⟩ := hc.bounded (hf.sub ha) hb
  have hd : along (turn (axis i)) (F-A) =ᶠ[tube c] along (turn (axis i)) F := by
    filter_upwards [(hf.sub ha).path (turn (axis i)),hf.path (turn (axis i))] with p h1 h2
    apply HasDerivAt.unique h1
    apply (HasDerivAt.sub_const (A p) h2).congr_of_eventuallyEq
    refine Eventually.of_forall fun s => ?_
    have hz : A (p+s • turn (axis i) p) = A p := by
      rw [show p+s • turn (axis i) p = (p.1,p.2+s • axis i) by ext <;> simp [turn]]
      exact he p _ fun k hk => by simp [axis,Pi.single_eq_of_ne (show k ≠ i by simpa using hk)]
    simp only [Pi.sub_apply,hz]
  have ht : Tendsto (fun s : ℝ => c+s • axis i) (𝓝 0) (𝓝 c) := by
    simpa using! (show Continuous (fun s : ℝ => c+s • axis i) by fun_prop).tendsto 0
  apply hc'.flat_slope (axis_entries i)
  filter_upwards [hl,ht.eventually (move_center hd),ht.eventually (hlim.angleD hc (hf.sub ha) haa i),
    ht.eventually haa.eventually_analyticAt] with t h1 h2 h3 h4
  have he := tendsto_nhds_unique h3 (h1.congr' (EventuallyEq.symm h2))
  rw [← he]
  exact h4.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (show
    HasDerivAt (fun s : ℝ => c+s • axis i) (axis i) t by
      simpa using ((hasDerivAt_id' t).smul_const (axis i)).const_add c)

theorem scale_tame (q : ℚ) (hh : Tame c j H) :
    Tame c (j+1) (scale q H) := (TameWithin.power q).mul (hh.exp trivial)

theorem scale_ne (c : Ang d) (q : ℚ) (H : Term d) : ∀ᶠ p in tube c, scale q H p ≠ 0 :=
  (positive_time c).mono fun _ ht =>
    mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' (Real.exp_ne_zero _)

theorem derivative_scaled (hc : Trichotomy c) (hf : Tame c h F) (hh : Tame c j H)
    (hi : Fixed e H) (hz : ∃ z, e z = axis i)
    (he : along (turn (axis i)) F =ᶠ[tube c] scale q H * U)
    {b : ℝ} (hl : ∀ᶠ z in 𝓝 (0 : Ang n), Tendsto U (tube (c+e z)) (𝓝 b)) : b = 0 := by
  have ht := (hf.mono (Set.Subset.refl _) (le_max_left h (j+1))).div
    ((scale_tame q hh).mono (Set.Subset.refl _) (le_max_right _ _)) (scale_ne c q H)
  obtain ⟨z,hz⟩ := hz
  have hd : along (turn (axis i)) (F / scale q H) =ᶠ[tube c] U := by
    filter_upwards [ht.path (turn (axis i)),hf.path (turn (axis i)),he,scale_ne c q H]
      with p h1 h2 h3 h4
    apply HasDerivAt.unique h1
    have hm := HasDerivAt.div_const h2 (scale q H p)
    rw [h3,Pi.mul_apply,mul_comm,mul_div_cancel_right₀ _ h4] at hm
    apply hm.congr_of_eventuallyEq
    refine Eventually.of_forall fun s => ?_
    have hx : H (p+s • turn (axis i) p) = H p := by
      rw [show p+s • turn (axis i) p = (p.1,p.2 + e (s • z)) by ext <;> simp [turn,hz]]
      exact hi p _
    simp only [Pi.div_apply,scale,hx]
    simp [turn]
  have h0 : Tendsto (fun s : ℝ => s • z) (𝓝 0) (𝓝 0) := by
    simpa using! (show Continuous (fun s : ℝ => s • z) by fun_prop).tendsto 0
  refine derivative_constant (i := i) hc ht ?_
  filter_upwards [h0.eventually hl,((shift_small c e).comp h0).eventually (move_center hd)]
    with s h1 h2
  simpa only [Function.comp_def,map_smul,hz] using! h1.congr' (EventuallyEq.symm h2)

end Scalar.Tail.Asymptotic
