import Scalar.ChartCoefficient
import Scalar.Chart

/-!
# Elementary Taylor coefficients

Finite jets record that all iterated derivatives in the small variables,
evaluated on the parameter face, are elementary periodic coefficients.
The analytic rules follow directly from the derivative identities. This
formulation avoids a choice of order for mixed derivatives.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Chart
open scoped Topology

abbrev Domain (d : ℕ) (ι : Type) := Ang d × Variables ι
abbrev FunctionOn (d : ℕ) (ι : Type) := Domain d ι → ℝ

variable {d k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {c : Ang d}
  {f g : FunctionOn d ι}

def smallAxis (i : ι) : Domain d ι := (0,Pi.single i 1)

def dSmall (i : ι) (f : FunctionOn d ι) (x : Domain d ι) : ℝ := fderiv ℝ f x (smallAxis i)

theorem analytic_D {x : Domain d ι} (h : AnalyticAt ℝ f x) (i : ι) :
    AnalyticAt ℝ (dSmall i f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (smallAxis (d := d) i)).analyticAt _).comp h.fderiv

def Jet (c : Ang d) : ℕ → FunctionOn d ι → Prop
  | 0, _ => True
  | k+1, f => AnalyticAt ℝ f (c,0) ∧ Coefficient c (fun θ => f (θ,0)) ∧
      ∀ i, Jet c k (dSmall i f)

def Prepared (c : Ang d) (f : FunctionOn d ι) : Prop := ∀ k, Jet c k f

namespace Jet

theorem drop (h : Jet c (k+1) f) : Jet c k f := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih => exact ⟨h.1,h.2.1,fun i => ih (h.2.2 i)⟩

theorem congr (h : Jet c k f) (he : f =ᶠ[𝓝 (c,0)] g) : Jet c k g := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.congr he,h.2.1.congr ?_,?_⟩
    · exact he.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)
    · exact fun i => ih (h.2.2 i) ((he.fderiv (𝕜 := ℝ)).mono fun _ hx => congrArg (· (smallAxis i)) hx)

theorem zero : Jet c k (0 : FunctionOn d ι) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨analyticAt_const,Coefficient.zero,?_⟩
    intro i
    apply ih.congr
    exact Eventually.of_forall fun p => by
      change 0 = (fderiv ℝ (fun _ : Domain d ι => (0:ℝ)) p) (smallAxis i)
      rw [fderiv_fun_const]; rfl

theorem constant {a : Ang d → ℝ} (ha : AnalyticAt ℝ a c) (hb : Coefficient c a) :
    Jet c k (fun p : Domain d ι => a p.1) := by
  cases k with
  | zero => trivial
  | succ k =>
    refine ⟨ha.comp (f := Prod.fst) (x := (c,0)) analyticAt_fst,hb,?_⟩
    intro i
    apply zero.congr
    filter_upwards [(continuous_fst.tendsto (c,(0 : Variables ι))).eventually
      ha.eventually_analyticAt] with p hp
    change 0 = (fderiv ℝ (a ∘ Prod.fst) p) (smallAxis i)
    rw [fderiv_comp p hp.differentiableAt differentiableAt_fst,hasFDerivAt_fst.fderiv]
    exact (map_zero (fderiv ℝ a p.1)).symm

theorem rat (q : ℚ) : Jet c k (fun _ : Domain d ι => (q : ℝ)) :=
  constant analyticAt_const (.rat q)

theorem one : Jet c k (1 : FunctionOn d ι) := constant analyticAt_const .one

theorem coord (i : ι) : Jet c k (fun p : Domain d ι => p.2 i) := by
  cases k with
  | zero => trivial
  | succ k =>
    let π : Domain d ι →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    refine ⟨π.analyticAt _,Coefficient.zero,?_⟩
    intro j
    have he : dSmall j (fun p : Domain d ι => p.2 i) = fun _ => if i = j then 1 else 0 := by
      ext p
      change (fderiv ℝ π p) (smallAxis j) = _
      rw [π.fderiv]
      exact Pi.single_apply j _ i
    rw [he]
    by_cases hj : i = j
    · simpa [hj] using! (one (k := k) (c := c) (ι := ι))
    · simpa [hj] using! (zero (k := k) (c := c) (ι := ι))

theorem add (h : Jet c k f) (h' : Jet c k g) : Jet c k (f+g) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.add h'.1,h.2.1.add h'.2.1,?_⟩
    intro i
    apply (ih (h.2.2 i) (h'.2.2 i)).congr
    filter_upwards [h.1.eventually_analyticAt,h'.1.eventually_analyticAt] with x hx hy
    rw [dSmall,fderiv_add hx.differentiableAt hy.differentiableAt]
    rfl

theorem sub (h : Jet c k f) (h' : Jet c k g) : Jet c k (f-g) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.sub h'.1,h.2.1.sub h'.2.1,?_⟩
    intro i
    apply (ih (h.2.2 i) (h'.2.2 i)).congr
    filter_upwards [h.1.eventually_analyticAt,h'.1.eventually_analyticAt] with x hx hy
    rw [dSmall,fderiv_sub hx.differentiableAt hy.differentiableAt]
    rfl

theorem neg (h : Jet c k f) : Jet c k (-f) := by simpa using zero.sub h

theorem mul (h : Jet c k f) (h' : Jet c k g) : Jet c k (f*g) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.mul h'.1,h.2.1.mul h'.2.1,?_⟩
    intro i
    apply ((ih h.drop (h'.2.2 i)).add (ih h'.drop (h.2.2 i))).congr
    filter_upwards [h.1.eventually_analyticAt,h'.1.eventually_analyticAt] with x hx hy
    rw [dSmall,fderiv_mul hx.differentiableAt hy.differentiableAt]
    rfl

theorem inv (h : Jet c k f) (hne : f (c,0) ≠ 0) : Jet c k f⁻¹ := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hco := (Coefficient.one.div h.2.1 hne)
    rw [one_div] at hco
    refine ⟨h.1.inv hne,hco,?_⟩
    intro i
    have hv := ih h.drop
    apply ((hv.mul hv).neg.mul (h.2.2 i)).congr
    filter_upwards [h.1.eventually_analyticAt,h.1.continuousAt.eventually_ne hne] with x hx hn
    have hd := (hasDerivAt_inv hn).comp_hasFDerivAt x hx.differentiableAt.hasFDerivAt
    change _ = fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ f) x (smallAxis i)
    rw [hd.fderiv]
    simp [dSmall,sq]

theorem sin_cos (h : Jet c k f) :
    Jet c k (fun p => Real.sin (f p)) ∧ Jet c k (fun p => Real.cos (f p)) := by
  induction k with
  | zero => exact ⟨trivial,trivial⟩
  | succ k ih =>
    obtain ⟨hs,hc⟩ := ih h.drop
    refine ⟨⟨Real.analyticAt_sin.comp h.1,h.2.1.sin,?_⟩,
      ⟨Real.analyticAt_cos.comp h.1,h.2.1.cos,?_⟩⟩
    · intro i
      apply (hc.mul (h.2.2 i)).congr
      filter_upwards [h.1.eventually_analyticAt] with x hx
      rw [dSmall,hx.differentiableAt.hasFDerivAt.sin.fderiv]
      rfl
    · intro i
      apply (hs.neg.mul (h.2.2 i)).congr
      filter_upwards [h.1.eventually_analyticAt] with x hx
      rw [dSmall,hx.differentiableAt.hasFDerivAt.cos.fderiv]
      rfl

theorem exp (h : Jet c k f) : Jet c k (fun p => Real.exp (f p)) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.rexp,h.2.1.exp,?_⟩
    intro i
    apply ((ih h.drop).mul (h.2.2 i)).congr
    filter_upwards [h.1.eventually_analyticAt] with x hx
    rw [dSmall,hx.differentiableAt.hasFDerivAt.exp.fderiv]
    rfl

theorem sum {σ : Type} {F : σ → FunctionOn d ι} (s : Finset σ) (h : ∀ j ∈ s, Jet c k (F j)) :
    Jet c k (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (k := k) (c := c) (ι := ι))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Jet

namespace Prepared

theorem analytic (h : Prepared c f) : AnalyticAt ℝ f (c,0) := (h 1).1

theorem coeff (h : Prepared c f) : Coefficient c (fun θ => f (θ,0)) := (h 1).2.1

theorem congr (h : Prepared c f) (he : f =ᶠ[𝓝 (c,0)] g) : Prepared c g :=
  fun k => (h k).congr he

theorem derivative (h : Prepared c f) (i : ι) : Prepared c (dSmall i f) := fun k => (h (k+1)).2.2 i

end Prepared
end Scalar.Tail.Asymptotic
