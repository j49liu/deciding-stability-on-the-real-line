import Scalar.ChartProfile

/-! # Profiles under removable division and substitution -/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter
open scoped Topology

variable {d n k : ℕ} {c : Ang d} {f g : Fn d n} {T : Identities}

theorem coordinate_deriv (hf : AnalyticAt ℝ f (c,0)) (i j : Fin n) :
    dSmall j (coord d i * f) =ᶠ[𝓝 (c,0)]
      (coord d i * dSmall j f + if i = j then f else 0) := by
  let π := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))
  filter_upwards [hf.eventually_analyticAt] with y hy
  change dSmall j ((⇑π)*f) y = _
  rw [dSmall,fderiv_mul π.differentiableAt hy.differentiableAt,π.fderiv]
  have hv : π (smallAxis j) = if i = j then 1 else 0 := Pi.single_apply _ _ _
  have hv' : π y = y.2 i := rfl
  by_cases hij : i = j
  · subst j; simp [hv,hv',dSmall,coord,add_comm]
  · simp [hv,hv',dSmall,coord,hij]

/-- Differentiating uᵢg gives the next numerator. In direction i the
extra summand g already has a profile of smaller depth. -/
theorem Profile.remove (hf : AnalyticAt ℝ f (c,0)) (i : Fin n) {m : ℕ} (hm : 0 < m)
    (h : Profile T c k (coord d i * f)) (he : Profile T c k (euler i m f)) :
    Profile T c k f := by
  induction k generalizing m f with
  | zero => trivial
  | succ k ih =>
    have hg := ih hf hm h.drop he.drop
    refine ⟨Witness.remove hf i hm h.1 he.1,?_⟩
    intro j
    refine ih (analytic_D hf j) (show 0 < m + (if i = j then 1 else 0) by omega) ?_
      ((he.2 j).congr (dSmall_euler hf m i j))
    have hx := (h.2 j).congr (coordinate_deriv hf i j)
    by_cases hij : i = j
    · simpa only [hij,ite_true,add_sub_cancel_right] using hx.sub hg
    · simpa only [hij,ite_false,add_zero] using hx

theorem All.remove (hf : AnalyticAt ℝ f (c,0)) (i : Fin n) (h : All T c (coord d i * f)) :
    All T c f := by
  intro k
  refine Profile.remove hf i Nat.one_pos (h k) (((h (k+1)).2 i).congr ?_)
  filter_upwards [coordinate_deriv hf i i] with p hp
  simp [hp,euler,coord,add_comm]

theorem Profile.row (r : List ℕ) : Profile T c k (fun p : Dom d n => rowVal p.2 r) := by
  by_cases hr : r = []
  · simpa [hr,rowVal] using! (zero (k := k) (c := c) (n := n) (T := T))
  simp only [rowVal,hr,ite_false]
  clear hr
  induction r with
  | nil => exact unit
  | cons i l ih =>
    have h : Profile T c k (fun y : Dom d n => entry y.2 i) := by
      by_cases hi : i < n
      · simpa [entry,hi] using! (coordinate (k := k) (c := c) (T := T) (⟨i,hi⟩ : Fin n))
      · simpa [entry,hi] using! (zero (k := k) (c := c) (n := n) (T := T))
    exact h.mul ih

theorem Profile.compose (w : Rows) {f : Fn d w.length} (h : Profile T c k f) :
    Profile T c k (f ∘ (transform w : Dom d n → _)) := by
  let u (i : Fin w.length) : Fn d n := fun y => rowVal y.2 (w.get i)
  induction k generalizing f with
  | zero => trivial
  | succ k ih =>
    have hu (j) : Profile T c (k+1) (u j) := row _
    refine ⟨h.1.compose w,?_⟩
    intro i
    apply Profile.congr _ (chain_rule (g := u) h.1.analytic (fun j => (hu j).1.analytic)
      (fun j => rowVal_zero (w.get j)) i).symm
    exact sum _ fun j _ => ((hu j).2 i).mul (ih (h.2 j))

end Scalar.Tail.Asymptotic.Face
