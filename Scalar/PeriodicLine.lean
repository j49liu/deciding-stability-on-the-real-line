import Scalar.Continuation
import Scalar.Transport
import Scalar.ChartCoefficient

/-! Transport of a coefficient along one line in the last angle block. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Set Filter Topology

variable {d n : ℕ} {a : Ang d → ℝ} {c : Ang d}

theorem local_constant {f : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨b,hb⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball 0 r).isPreconnected (f := f)
    (fun t ht => (hs ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hs ht).deriv)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
  exact (hb _ ht).trans (hb _ (Metric.mem_ball_self hr)).symm

theorem local_exp {f : ℝ → ℝ} {k : ℝ}
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt f (k * f t) t) :
    ∀ᶠ t in 𝓝 0, f t = f 0 * Real.exp (k*t) := by
  have hc : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => f s / Real.exp (k*s)) 0 t := by
    filter_upwards [h] with t ht
    have hh := ht.div ((hasDerivAt_id' t).const_mul k).exp (Real.exp_ne_zero _)
    convert hh using 1
    ring
  filter_upwards [local_constant hc] with t ht
  exact (div_eq_iff (Real.exp_ne_zero _)).mp (by simpa using ht)

theorem local_affine {f : ℝ → ℝ} {k : ℝ} (h : ∀ᶠ t in 𝓝 0, HasDerivAt f k t) :
    ∀ᶠ t in 𝓝 0, f t = f 0 + k*t := by
  have hc : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => f s - k*s) 0 t := by
    filter_upwards [h] with t ht
    simpa using! ht.sub ((hasDerivAt_id' t).const_mul k)
  filter_upwards [local_constant hc] with t ht
  simp only [mul_zero,sub_zero] at ht
  linarith

@[simp] theorem aenv_ray (c v : Ang d) (t : ℝ) :
    ray (aenv c) (aenv v) t = aenv (c+t • v) := by
  funext i
  cases i with
  | zero => simp [aenv,env,ray]
  | succ i => by_cases h : i < d <;> simp [aenv,env,ray,h]

theorem line_transfer {f : MExpr} (he : ∀ᶠ z in 𝓝 c, a z = f.eval (aenv z))
    (hd : f.Defined (aenv c)) (v : Ang d)
    {g : ℂ → ℂ} (hg : ∀ z, AnalyticAt ℂ g z)
    (h : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (a (c + t • v) : ℂ) = g t)
    (u : ℝ) (hu : f.Defined (aenv (c + u • v))) :
    (f.eval (aenv (c + u • v)) : ℂ) = g u := by
  have ht : Tendsto (fun s : ℝ => c + s • v) (𝓝 0) (𝓝 c) := by
    simpa using! (show Continuous (fun s : ℝ => c + s • v) by fun_prop).tendsto 0
  have hh : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (f.eval (ray (aenv c) (aenv v) t) : ℂ) = g t := by
    filter_upwards [h,ht.eventually he] with t h1 h2
    rw [aenv_ray,← h2,h1]
  exact (aenv_ray c v u) ▸ line_agrees (by simpa using hd) hg hh u (by simpa using hu)

def BlockMap (e : Ang n →L[ℝ] Ang d) : Prop :=
  ∀ j, (∀ z, e z j = 0) ∨ ∃ i, ∀ z, e z j = z i

theorem BlockMap.periods {e : Ang n →L[ℝ] Ang d} (he : BlockMap e)
    (c : Ang d) {x y : Ang n} (h : project x = project y) (j : Fin d) :
    ∃ m : ℤ, (c + (2*Real.pi) • e x) j = (c + (2*Real.pi) • e y) j + m * (2*Real.pi) := by
  rcases he j with hz|⟨i,hi⟩
  · exact ⟨0,by simp [hz]⟩
  have heq : ((↑(x i - y i)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp heq
  simp only [zsmul_eq_mul,mul_one] at hm
  refine ⟨m,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi,hm]
  ring

theorem BlockMap.periodic {e : Ang n →L[ℝ] Ang d} (he : BlockMap e)
    (c : Ang d) {x y : Ang n} (h : project x = project y)
    {f : MExpr} (hf : Periodic d f) :
    let z := fun u => aenv (c + (2*Real.pi) • e u)
    (f.Defined (z x) ↔ f.Defined (z y)) ∧ f.eval (z x) = f.eval (z y) := by
  apply hf
  intro j
  obtain ⟨m,hm⟩ := he.periods c h j
  rw [hm,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  exact ⟨rfl,rfl⟩

end Scalar.Tail.Asymptotic
