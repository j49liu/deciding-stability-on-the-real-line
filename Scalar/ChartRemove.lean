import Scalar.ChartEulerTest

/-! # Sound removal of a coordinate factor on every face -/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter
open scoped Topology

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b z u v : MExpr} {f g : Fn d n}
  {i : Fin n} {m : ℕ}

def coord (d : ℕ) (i : Fin n) : Fn d n := fun p => p.2 i

theorem analytic_coord (i : Fin n) : AnalyticAt ℝ (coord d i) (c,0) :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))).analyticAt _

theorem divide (hf : AnalyticAt ℝ f (c,0)) (i : Fin n)
    (hz : ∀ᶠ p in 𝓝 ((c,0) : Dom d n), f (p.1,shut [i.val] p.2) = 0) :
    ∃ g : Fn d n, AnalyticAt ℝ g (c,0) ∧ f =ᶠ[𝓝 (c,0)] coord d i * g := by
  let ℓ : Dom d n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let P := ContinuousLinearMap.id ℝ (Dom d n) - ℓ.smulRight (smallAxis i)
  have hP (p : Dom d n) : p - P p = ℓ p • smallAxis i := sub_sub_cancel _ _
  have proj (p : Dom d n) : P p = (p.1,shut [i.val] p.2) := by
    ext j
    · change p.1 j - p.2 i * (0:ℝ) = p.1 j
      simp
    · change p.2 j - p.2 i * ((Pi.single i 1 : Ang n) j) = _
      by_cases hj : j = i
      · simp [hj,shut]
      · simp [hj,shut,show j.val ≠ i.val from fun h => hj (Fin.ext h)]
  obtain ⟨g,hg,he⟩ := Chart.Division.factor hf P (smallAxis i) ℓ hP (by rw [proj];simp) rfl
  refine ⟨g,hg,?_⟩
  filter_upwards [he,hz] with p he' hz'
  rw [proj,hz',sub_zero] at he'
  exact he'

theorem vanish (hf : AnalyticAt ℝ f (c,0)) (hb : Evaluates c [i.val] b f)
    (T : Identities) (ht : T.test (clip d n [i.val] b)) :
    ∀ᶠ p in 𝓝 ((c,0) : Dom d n), f (p.1,shut [i.val] p.2) = 0 := by
  have he : AnalyticAt ℝ (fun p : Dom d n => f (p.1,shut [i.val] p.2)) (c,0) :=
    hf.comp_of_eq shut_analytic (by simp)
  apply extend_positive he (show AnalyticAt ℝ (0 : Fn d n) (c,0) from analyticAt_const)
  filter_upwards [(shut_tendsto c [i.val]).eventually hb] with y hy hy'
  have hp := on_shut (s := [i.val]) hy'
  obtain ⟨ha,he'⟩ := hy hp
  exact he'.symm.trans (T.face_zero ht (p := (y.1,shut [i.val] y.2)) hp ha)

theorem quotient (ha : Evaluates c s a (coord d i * f)) (hi : i.val ∉ s) :
    Evaluates c s (.div a (slot d i)) f := by
  filter_upwards [ha] with p hp h
  obtain ⟨h₁,h₂⟩ := hp h
  have hᵢ : 0 < p.2 i := by simpa [hi] using h i
  refine ⟨⟨h₁,trivial,?_⟩,?_⟩
  · rw [slot_eval]; exact hᵢ.ne'
  · rw [MExpr.eval,h₂,slot_eval,Pi.mul_apply,coord,mul_comm,mul_div_cancel_right₀ _ hᵢ.ne']

theorem evaluated_euler (hf : AnalyticAt ℝ f (c,0)) (hg : AnalyticAt ℝ g (c,0))
    (ha : Evaluates c [] a f) (hb : Evaluates c [] b g) (T : Identities)
    (ht : T.test (clip d n [] (testExpr d n i m a b))) :
    g =ᶠ[𝓝 (c,0)] euler i m f := by
  apply extend_positive hg (analytic_euler hf i m)
  filter_upwards [test_eval hf ha hb i m] with y hy hy'
  obtain ⟨hd,he⟩ := hy hy'
  exact (sub_eq_zero.mp (he.symm.trans (T.face_zero ht hy' hd))).symm

def output (d i m : ℕ) (s : Mask) (b v : MExpr) :=
  if i ∈ s then MExpr.div v (.nat m) else MExpr.div b (slot d i)

theorem eval_output (hb : Evaluates c s b (coord d i * f))
    (hv : Evaluates c s v (euler i m f)) (hm : 0 < m) :
    Evaluates c s (output d i m s b v) f := by
  unfold output
  split
  · rename_i hi
    filter_upwards [hv] with y hy h
    obtain ⟨h₁,h₂⟩ := hy h
    have hz : y.2 i = 0 := by simpa [hi] using h i
    have hn : (m : ℝ) ≠ 0 := by positivity
    exact ⟨⟨h₁,trivial,hn⟩,by simp [MExpr.eval,h₂,euler,hz,hn]⟩
  · exact quotient hb ‹_›

theorem remove_sound (T : Identities) (hm : 0 < m)
    (hz : T.test (clip d n [i.val] z))
    (he : T.test (clip d n [] (testExpr d n i m (.div a (slot d i)) u)))
    {p q r : List MExpr}
    (h₁ : Correct (d,n,s,a,b,p)) (h₂ : Correct (d,n,[i.val],a,z,q))
    (h₃ : Correct (d,n,s,u,v,r)) :
    Correct (d,n,s,.div a (slot d i),output d i m s b v,p++q++r) := by
  intro c hc
  obtain ⟨⟨hp,hq⟩,hr⟩ := guards_append.mp hc |>.imp_left guards_append.mp
  obtain ⟨f,hf,ha,hb⟩ := h₁ c hp
  obtain ⟨g,hg,hg'⟩ := divide hf i (vanish hf (h₂.get hq hf ha) T hz)
  obtain ⟨h,hh,hu,hv⟩ := h₃ c hr
  have hq' := quotient (ha.congr hg') (by simp)
  have hl := evaluated_euler hg hh hq' hu T he
  exact ⟨g,hg,hq',eval_output (hb.congr hg') (hv.congr hl) hm⟩

end Scalar.Tail.Asymptotic.Face
