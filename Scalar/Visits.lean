import Scalar.Clock

/-! A quantitative induction step for successive blocks of angles. -/

namespace Scalar.Tail
noncomputable section
open Set Filter Topology

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def project (x : ι → ℝ) : UnitAddTorus ι := fun i => ↑(x i)

theorem project_dist (x y : ι → ℝ) : dist (project x) (project y) ≤ ‖x-y‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h : ‖((↑(x i - y i)) : UnitAddCircle)‖ ≤ ‖x i - y i‖ :=
    QuotientAddGroup.norm_mk_le_norm
  simpa [project] using h.trans (norm_le_pi_norm (x - y) i)

omit [Fintype ι] in
@[simp] theorem project_shift (x p : ι → ℝ) (τ : ℝ) :
    project (x + τ • p) = project x + line p τ := by
  ext i
  simp [line, project]

/-- Soundness for one block. W is the target for all earlier angles. -/
theorem visit_step {w w' : ℝ → E} {z z' : ℝ → (ι → ℝ)} {u μ : ℝ → ℝ}
    {a H r c ε : ℝ} {p : ι → ℝ} {W : Set E} {Z : Set (UnitAddTorus ι)}
    (ha : 0 < a) (hc : 0 ≤ c) (he : 0 ≤ ε) (hr : c * H < r)
    (hw0 : Metric.closedBall (w a) r ⊆ W)
    (hcl : IsClosed {t | ‖w t - w a‖ ≤ r})
    (hu : ∀ t ≥ a, w t ∈ W → HasDerivAt u (μ t) t)
    (hw : ∀ t ≥ a, w t ∈ W → HasDerivAt w (w' t) t)
    (hz : ∀ t ≥ a, w t ∈ W → HasDerivAt z (z' t) t)
    (hμ : ∀ t ≥ a, w t ∈ W → 1/t ≤ μ t)
    (hd : ∀ t ≥ a, w t ∈ W → ‖w' t‖ ≤ c * μ t)
    (hf : ∀ t ≥ a, w t ∈ W → ‖z' t - μ t • p‖ ≤ ε * μ t)
    (hcover : ∀ x, ∃ τ ∈ Icc (0:ℝ) H, Metric.closedBall (x + line p τ) (ε * H) ⊆ Z) :
    ∃ b ≥ a, w b ∈ W ∧ project (z b) ∈ Z := by
  obtain ⟨τ,ht,hball⟩ := hcover (project (z a))
  have hm : ∀ t, ‖w t - w a‖ ≤ r → w t ∈ W :=
    fun t ht => hw0 (by rwa [Metric.mem_closedBall,dist_eq_norm])
  obtain ⟨b,hab,hb,hseg⟩ := reach_clock (w := w) (w' := w') (u := u) (μ := μ)
    ha ht.1 hc ((mul_le_mul_of_nonneg_left ht.2 hc).trans_lt hr) hcl
    (fun t h he => hu t h (hm _ he)) (fun t h he => hw t h (hm _ he))
    (fun t h he => hμ t h (hm _ he)) (fun t h he => hd t h (hm _ he))
  have hsub : ∀ t ∈ Icc a b, w t ∈ W := fun t ht => hm _ (hseg t ht)
  refine ⟨b,hab,hsub _ (right_mem_Icc.mpr hab),hball ?_⟩
  rw [Metric.mem_closedBall, ← project_shift]
  apply (project_dist _ _).trans
  have hx : ∀ t ∈ Icc a b, HasDerivAt (fun s => z s - (u s - u a) • p)
      (z' t - μ t • p) t := fun t ht =>
    (hz t ht.1 (hsub t ht)).sub (((hu t ht.1 (hsub t ht)).sub_const _).smul_const p)
  have htrack := track (u := u) (μ := μ) (c := ε) hab
    (fun t ht => hu t ht.1 (hsub t ht)) hx (fun t ht => hf t ht.1 (hsub t ht))
  rw [hb,sub_self,zero_smul,sub_zero] at htrack
  convert htrack.trans (mul_le_mul_of_nonneg_left ht.2 he) using 2
  abel


/-- Consequence of compactness used before any ODE estimates. -/
theorem cover_time {v : ι → ℝ} (h : Nonresonant v)
    {Z : Set (UnitAddTorus ι)} (ho : IsOpen Z) (hz : Z.Nonempty) :
    ∃ H ε : ℝ, 0 < H ∧ 0 < ε ∧ ∀ x, ∃ τ ∈ Icc (0:ℝ) H,
      Metric.closedBall (x + line v τ) (ε * H) ⊆ Z := by
  obtain ⟨r, hr, T, ht, hv⟩ := uniform_visits h ho hz
  obtain ⟨m, hm⟩ := T.finite_toSet.bddAbove
  let H : ℝ := |(m:ℝ)| + 1
  have hp : 0 < H := by unfold H; positivity
  refine ⟨H, r/H, hp, by positivity, fun x => ?_⟩
  obtain ⟨t,h₁,h₂⟩ := hv x
  refine ⟨t, ⟨by exact_mod_cast (ht t h₁).le, ?_⟩, by rwa [div_mul_cancel₀ r hp.ne']⟩
  have htm : (t : ℝ) ≤ m := by exact_mod_cast (show t ≤ m from hm h₁)
  exact htm.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

/-- A directional approximation valid on a small lower box lifts repeated
visits to that box to repeated visits of the combined system. The velocity
is normalized by one signed, unwrapped component of the last block. -/
theorem recurrence {w w' : ℝ → E} {z z' : ℝ → (ι → ℝ)} {u μ : ℝ → ℝ}
    {W : Set E} {Z : Set (UnitAddTorus ι)} {y : E} {v : ι → ℝ}
    (hy : ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, ∃ a ≥ s, dist (w a) y < δ)
    (hv : Nonresonant v) (ho : IsOpen Z) (hz : Z.Nonempty)
    (htube : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      Metric.closedBall y (2*r) ⊆ W ∧
      (∀ a, dist (w a) y < r → IsClosed {t | ‖w t - w a‖ ≤ r}) ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ t in atTop, dist (w t) y ≤ 2*r →
        HasDerivAt u (μ t) t ∧ HasDerivAt w (w' t) t ∧ HasDerivAt z (z' t) t ∧
        1/t ≤ μ t ∧ ‖w' t‖ ≤ c * μ t ∧ ‖z' t - μ t • v‖ ≤ ε * μ t) :
    ∀ s : ℝ, ∃ b ≥ s, w b ∈ W ∧ project (z b) ∈ Z := by
  obtain ⟨H,ε,hH,he,hcov⟩ := cover_time hv ho hz
  obtain ⟨r,hr,hW,hcl,ht⟩ := htube ε he
  let c := (r / 2) / H
  have hc : 0 < c := by unfold c; positivity
  have hcr : c * H < r := by
    unfold c
    rw [div_mul_cancel₀ _ hH.ne']
    linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht c hc)
  intro s
  obtain ⟨a,ha,hwa⟩ := hy r hr (max s (max M 1))
  have hpos : 0 < a := by grind
  have h0 : Metric.closedBall (w a) r ⊆ Metric.closedBall y (2*r) := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x (w a) y]
  have h (t : ℝ) (h : a ≤ t) (hw : w t ∈ Metric.closedBall y (2*r)) :=
    hM t (by grind) hw
  obtain ⟨b, hab, hb, hz⟩ := visit_step (μ := μ) (u := u) (z := z) (z' := z') (w' := w')
    hpos hc.le he.le hcr h0 (hcl a hwa)
    (fun t ht hw => (h t ht hw).1) (fun t ht hw => (h t ht hw).2.1)
    (fun t ht hw => (h t ht hw).2.2.1) (fun t ht hw => (h t ht hw).2.2.2.1)
    (fun t ht hw => (h t ht hw).2.2.2.2.1) (fun t ht hw => (h t ht hw).2.2.2.2.2) hcov
  exact ⟨b, le_trans (le_trans (le_max_left _ _) ha) hab, hW hb, hz⟩

end
end Scalar.Tail
