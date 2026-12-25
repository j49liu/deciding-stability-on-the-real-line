import Scalar.Kronecker

/-!
# Tracking one block of angles up to a prescribed clock time

The clock is the signed displacement of one component of the fast block.
We use comparison with log and continuous induction on the interval of physical
times. No inverse time parametrization or global regularity is needed.
-/
namespace Scalar.Tail
open Set Filter Topology Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {u μ : ℝ → ℝ} {w w' : ℝ → E}

theorem track {c : ℝ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (μ t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (h : ∀ t ∈ Icc a b, ‖w' t‖ ≤ c * μ t) :
    ‖w b - w a‖ ≤ c * (u b - u a) := by
  have hw' : ∀ t ∈ Icc a b, HasDerivAt (fun s => w s - w a) (w' t) t :=
    fun t ht => (hw t ht).sub_const _
  have hu' : ∀ t ∈ Icc a b, HasDerivAt (fun s => c * (u s - u a)) (c * μ t) t :=
    fun t ht => ((hu t ht).sub_const _).const_mul _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f' := w') (B' := fun t => c * μ t)
    (fun t ht => (hw' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hw' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) (fun t ht => (hu' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => h t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)

theorem log_le_clock (ha : 0 < a) (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (μ t) t)
    (h : ∀ t ∈ Icc a b, 1/t ≤ μ t) :
    log b - log a ≤ u b - u a := by
  have hl : ∀ t ∈ Icc a b, HasDerivAt (fun s => log s - log a) (1/t) t := by
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (ha.trans_le ht.1).ne').sub_const (log a)
  have hu' : ∀ t ∈ Icc a b, HasDerivAt (fun s => u s - u a) (μ t) t :=
    fun t ht => (hu t ht).sub_const _
  exact image_le_of_deriv_right_le_deriv_boundary
    (f' := fun t => 1/t) (B' := μ)
    (fun t ht => (hl t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hl t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp) (fun t ht => (hu' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => h t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)

theorem reach_clock {r c τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (hc : 0 ≤ c)
    (hr : c * τ < r) (closed : IsClosed {t | ‖w t - w a‖ ≤ r})
    (hu : ∀ t ≥ a, ‖w t - w a‖ ≤ r → HasDerivAt u (μ t) t)
    (hw : ∀ t ≥ a, ‖w t - w a‖ ≤ r → HasDerivAt w (w' t) t)
    (hμ : ∀ t ≥ a, ‖w t - w a‖ ≤ r → 1/t ≤ μ t)
    (hd : ∀ t ≥ a, ‖w t - w a‖ ≤ r → ‖w' t‖ ≤ c * μ t) :
    ∃ b ≥ a, u b - u a = τ ∧ ∀ t ∈ Icc a b, ‖w t - w a‖ ≤ r := by
  let S := {t | ‖w t - w a‖ ≤ r}
  have hpos := (mul_nonneg hc hτ).trans_lt hr
  have hstart : a ∈ S := by simpa [S] using hpos.le
  have ht := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (τ + log a))
  obtain ⟨b,hab,hb⟩ := ((eventually_ge_atTop a).and ht).exists
  by_contra he
  have hlt (t) (hat : a ≤ t) (hs : Icc a t ⊆ S) : u t - u a < τ := by
    by_contra! hge
    have hcon : ContinuousOn (fun x => u x - u a) (Icc a t) :=
      fun x hx => ((hu x hx.1 (hs hx)).sub_const _).continuousAt.continuousWithinAt
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hat hcon
      (show τ ∈ Icc (u a - u a) (u t - u a) from ⟨by simpa using hτ, hge⟩)
    exact he ⟨y,hy.1,hy',fun x hx => hs ⟨hx.1,hx.2.trans hy.2⟩⟩
  have hs : Icc a b ⊆ S := by
    apply (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hstart
    intro t ht hsub
    have hbnd := track (a := a) (b := t) (u := u) (w := w) (μ := μ) (w' := w') (c := c)
      ht.1 (fun x hx => hu x hx.1 (hsub hx)) (fun x hx => hw x hx.1 (hsub hx))
      (fun x hx => hd x hx.1 (hsub hx))
    have hh := hbnd.trans_lt ((mul_le_mul_of_nonneg_left (hlt t ht.1 hsub).le hc).trans_lt hr)
    have hct := ((hw t ht.1 (hsub (right_mem_Icc.mpr ht.1))).sub_const (w a)).continuousAt.norm
    exact mem_nhdsWithin_of_mem_nhds ((hct.eventually (gt_mem_nhds hh)).mono
            (fun _ h => le_of_lt h))
  have hh := log_le_clock (u := u) (μ := μ) ha hab (fun x hx => hu x hx.1 (hs hx))
    (fun x hx => hμ x hx.1 (hs hx))
  have := hlt b hab hs
  linarith

end Scalar.Tail
