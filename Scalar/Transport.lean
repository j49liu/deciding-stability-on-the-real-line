import Scalar.Visits

/-!
# Rigidity of periodic transport

A real exponential law along a dense linear flow has zero exponent
on every open set on which a nonzero coefficient is continuous.
Only regular endpoints of a segment are used in the transport law.
-/

noncomputable section
namespace Scalar.Tail
open Set Filter Topology

variable {ι : Type} [Fintype ι] {v : ι → ℝ}

omit [Fintype ι] in
theorem open_project : IsOpenMap (project (ι := ι)) :=
  IsOpenMap.piMap (f := fun _ : ι => (fun t : ℝ => (t : UnitAddCircle)))
    (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem late_line (h : Nonresonant v) (p : UnitAddTorus ι) {U : Set (UnitAddTorus ι)}
    (ho : IsOpen U) (hu : U.Nonempty) (T : ℝ) :
    ∃ t ≥ T, p + line v t ∈ U := by
  obtain ⟨r,hr,L,hl,hv⟩ := uniform_visits h ho hu
  obtain ⟨q,hq,h'⟩ := hv (p + line v T)
  exact ⟨T + q, le_add_of_nonneg_right (by exact_mod_cast (hl q hq).le),
    by rw [line_add,← add_assoc]; exact h' (Metric.mem_closedBall_self hr.le)⟩

theorem late_lift {E : Type} [TopologicalSpace E] {π : E → UnitAddTorus ι}
    (hπ : IsOpenMap π) (h : Nonresonant v) (p : UnitAddTorus ι) {x : E} {s : Set E}
    (hs : s ∈ 𝓝 x) (T : ℝ) :
    ∃ (t : ℝ) (y : E), T ≤ t ∧ y ∈ s ∧ π y = p + line v t := by
  obtain ⟨u,hu,ho,hx⟩ := mem_nhds_iff.mp (hπ.image_mem_nhds hs)
  obtain ⟨t,ht,h'⟩ := late_line h p ho ⟨_,hx⟩ T
  obtain ⟨y,hy,he⟩ := hu h'
  exact ⟨t,y,ht,hy,he⟩

theorem transport_rigid {E : Type} [TopologicalSpace E] {π : E → UnitAddTorus ι}
    (hπ : IsOpenMap π) (h : Nonresonant v) {s : Set E} (ho : IsOpen s)
    {c : E → ℝ} (hc : ContinuousOn c s) {x : E} (hx : x ∈ s) (hn : c x ≠ 0) (k : ℝ)
    (hl : ∀ y ∈ s, ∀ t : ℝ, π y = π x + line v t → c y = c x * Real.exp (k * t)) :
    k = 0 ∧ ∀ y ∈ s, c y = c x := by
  have hk : k = 0 := by
    by_contra hne
    have hlog := (Real.continuousAt_log hn).comp (hc.continuousAt (ho.mem_nhds hx))
    have H : {y | |Real.log (c y) - Real.log (c x)| < 1} ∈ 𝓝 x := by
      filter_upwards [hlog.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)] with y hy
      exact (Real.dist_eq _ _).symm ▸ (Metric.mem_ball.mp hy)
    obtain ⟨t,y,ht,⟨hy,hy'⟩,he⟩ := late_lift hπ h (π x)
      (inter_mem (ho.mem_nhds hx) H) (1 / |k|)
    change |Real.log (c y) - Real.log (c x)| < 1 at hy'
    rw [hl y hy t he,Real.log_mul hn (Real.exp_ne_zero _),Real.log_exp,
      add_sub_cancel_left,abs_mul] at hy'
    have hp := (div_le_iff₀ (abs_pos.mpr hne)).mp ht
    rw [mul_comm] at hp
    exact hy'.not_ge (hp.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)))
  refine ⟨hk,?_⟩
  intro y hy
  by_contra hn'
  have hd := (hc.continuousAt (ho.mem_nhds hy)).eventually_ne hn'
  obtain ⟨t,z,_,⟨hz,hz'⟩,he⟩ := late_lift hπ h (π x) (inter_mem (ho.mem_nhds hy) hd) 0
  exact hz' (by simp [hl z hz t he,hk])

/-- The last contradiction in the fast-angle argument. -/
theorem no_affine_period {c u : ℝ} (h : c ≠ 0) {f : ℝ → ℝ} (hu : u ≠ 0)
    (hp : f u = f 0) (hl : f u = f 0 + c*u) : False := by
  exact mul_ne_zero h hu (by linarith)

end Scalar.Tail
