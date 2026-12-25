import Scalar.ChartWitness

/-!
# Finite families of certified derivatives

A profile of depth k supplies the face formulas needed through order k.
The product and chain rules reduce derivative requests to smaller depth.
During removable division the Euler identity handles the new missing
value, and the derivative of the old numerator handles all other faces.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter
open scoped Topology

variable {d n k : ℕ} {c : Ang d} {f g : Fn d n} {T : Identities}

def Profile (T : Identities) (c : Ang d) : ℕ → Fn d n → Prop
  | 0, _ => True
  | k+1, f => Witness T c f ∧ ∀ i, Profile T c k (dSmall i f)

def All (T : Identities) (c : Ang d) (f : Fn d n) : Prop := ∀ k, Profile T c k f

namespace Profile

theorem drop (h : Profile T c (k+1) f) : Profile T c k f := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih => exact ⟨h.1,fun i => ih (h.2 i)⟩

theorem congr (h : Profile T c k f) (he : f =ᶠ[𝓝 (c,0)] g) : Profile T c k g := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    exact ⟨h.1.congr he,fun i =>
      ih (h.2 i) ((he.fderiv (𝕜 := ℝ)).mono fun _ hx => congrArg (· (smallAxis i)) hx)⟩

theorem zero : Profile T c k (0 : Fn d n) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,fun i => ih.congr ?_⟩
    · simpa [MExpr.eval] using!
        (Witness.coefficient (T := T) (c := c) (n := n) (a := .nat 0) trivial)
    · exact Eventually.of_forall fun p => by
        change 0 = (fderiv ℝ (fun _ : Dom d n => (0:ℝ)) p) (smallAxis i)
        rw [fderiv_fun_const]; rfl

theorem constant {a : Ang d → ℝ} (ha : AnalyticAt ℝ a c) (hb : Coefficient c a) :
    Profile T c k (fun p : Dom d n => a p.1) := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨b,_,hdef,hb⟩ := hb
    refine ⟨(Witness.coefficient hdef).congr ?_,?_⟩
    · exact (EventuallyEq.symm hb).comp_tendsto (continuous_fst.tendsto _)
    intro i
    apply zero.congr
    filter_upwards [(continuous_fst.tendsto (c,(0 : Ang n))).eventually ha.eventually_analyticAt] with p hp
    change 0 = (fderiv ℝ (a ∘ Prod.fst) p) (smallAxis i)
    rw [fderiv_comp p hp.differentiableAt differentiableAt_fst,hasFDerivAt_fst.fderiv]
    exact (map_zero (fderiv ℝ a p.1)).symm

theorem unit : Profile T c k (1 : Fn d n) := constant analyticAt_const .one

theorem coordinate (i : Fin n) : Profile T c k (coord d i) := by
  cases k with
  | zero => trivial
  | succ k =>
    refine ⟨Witness.coordinate _,?_⟩
    intro j
    have he : dSmall j (coord d i) = fun _ => if i = j then 1 else 0 := by
      ext p
      let π := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))
      change (fderiv ℝ π p) (smallAxis j) = _
      rw [π.fderiv]
      exact Pi.single_apply j _ i
    rw [he]
    by_cases hj : i = j
    · simpa [hj] using! (unit (T := T) (k := k) (c := c) (n := n))
    · simpa [hj] using! (zero (T := T) (k := k) (c := c) (n := n))

theorem add (h : Profile T c k f) (h' : Profile T c k g) : Profile T c k (f+g) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.add h'.1,fun i => (ih (h.2 i) (h'.2 i)).congr ?_⟩
    filter_upwards [h.1.analytic.eventually_analyticAt,h'.1.analytic.eventually_analyticAt] with x hx hy
    rw [dSmall,fderiv_add hx.differentiableAt hy.differentiableAt]; rfl

theorem sub (h : Profile T c k f) (h' : Profile T c k g) : Profile T c k (f-g) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.sub h'.1,fun i => (ih (h.2 i) (h'.2 i)).congr ?_⟩
    filter_upwards [h.1.analytic.eventually_analyticAt,h'.1.analytic.eventually_analyticAt] with x hx hy
    rw [dSmall,fderiv_sub hx.differentiableAt hy.differentiableAt]; rfl

theorem neg (h : Profile T c k f) : Profile T c k (-f) := by simpa using zero.sub h

theorem mul (h : Profile T c k f) (h' : Profile T c k g) : Profile T c k (f*g) := by
  induction k generalizing f g with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.mul h'.1,fun i => ((ih h.drop (h'.2 i)).add (ih h'.drop (h.2 i))).congr ?_⟩
    filter_upwards [h.1.analytic.eventually_analyticAt,h'.1.analytic.eventually_analyticAt] with x hx hy
    rw [dSmall,fderiv_mul hx.differentiableAt hy.differentiableAt]; rfl

theorem inv (h : Profile T c k f) (hne : f (c,0) ≠ 0) : Profile T c k f⁻¹ := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hv := ih h.drop
    refine ⟨h.1.inv hne,fun i => ((hv.mul hv).neg.mul (h.2 i)).congr ?_⟩
    filter_upwards [h.1.analytic.eventually_analyticAt,h.1.analytic.continuousAt.eventually_ne hne]
      with x hx hn
    have hd := (hasDerivAt_inv hn).comp_hasFDerivAt x hx.differentiableAt.hasFDerivAt
    change _ = fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ f) x (smallAxis i)
    rw [hd.fderiv]
    simp [dSmall,sq]

theorem sin_cos (h : Profile T c k f) :
    Profile T c k (fun p => Real.sin (f p)) ∧ Profile T c k (fun p => Real.cos (f p)) := by
  induction k with
  | zero => exact ⟨trivial,trivial⟩
  | succ k ih =>
    obtain ⟨hs,hc⟩ := ih h.drop
    refine ⟨⟨h.1.sin,fun i => (hc.mul (h.2 i)).congr ?_⟩,
      ⟨h.1.cos,fun i => (hs.neg.mul (h.2 i)).congr ?_⟩⟩
    · filter_upwards [h.1.analytic.eventually_analyticAt] with x hx
      rw [dSmall,hx.differentiableAt.hasFDerivAt.sin.fderiv]; rfl
    · filter_upwards [h.1.analytic.eventually_analyticAt] with x hx
      rw [dSmall,hx.differentiableAt.hasFDerivAt.cos.fderiv]; rfl

theorem exp (h : Profile T c k f) : Profile T c k (fun p => Real.exp (f p)) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨h.1.exp,fun i => ((ih h.drop).mul (h.2 i)).congr ?_⟩
    filter_upwards [h.1.analytic.eventually_analyticAt] with x hx
    rw [dSmall,hx.differentiableAt.hasFDerivAt.exp.fderiv]; rfl

theorem sum {σ : Type} {F : σ → Fn d n} (s : Finset σ) (h : ∀ j ∈ s, Profile T c k (F j)) :
    Profile T c k (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (T := T) (k := k) (c := c) (n := n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Profile
end Scalar.Tail.Asymptotic.Face
