import Scalar.ChartJetShift

/-!
# Building tame expressions from charts and monomials

A chart may use any finite family of small monomials. Products concatenate
the families. To add two outer monomials, factor out the larger one and
append their ratio as a small variable. The cancellation test is needed
when dividing or deciding whether a bounded input is a chart by itself.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Chart
open scoped Topology

variable {d : ℕ} {c : Ang d} {V W : Type} [Zero V] [LT V]
  {M : V → Term d} {A B : Term d}

def Charted (c : Ang d) (M : V → Term d) (A : Term d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (v : ι → V) (f : FunctionOn d ι),
    (∀ i, 0 < v i) ∧ Constructed c f ∧
    A =ᶠ[tube c] fun p => f (p.2, inputs M v p)

def Rep (c : Ang d) (M : V → Term d) (A : Term d) : Prop :=
  ∃ b C, Charted c M C ∧ A =ᶠ[tube c] M b * C

def Extends [Zero W] [LT W] (M : V → Term d) (N : W → Term d) : Prop :=
  ∀ v, ∃ w, (0 < v → 0 < w) ∧ M v = N w

theorem tube_near {P : Point d → Prop} (h : ∀ᶠ p in tube c, P p) :
    ∀ᶠ y in 𝓝 c, ∀ᶠ p in tube y, P p := by
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 c, y ∈ t from ht)] with y hy
  exact Filter.mem_prod_iff.mpr ⟨s,hs,t,hy,hst⟩

theorem Rep.congr (h : Rep c M A) (he : A =ᶠ[tube c] B) : Rep c M B := by
  obtain ⟨b,C,hC,he'⟩ := h
  exact ⟨b,C,hC,he.symm.trans he'⟩

namespace Charted

theorem congr (h : Charted c M A) (he : A =ᶠ[tube c] B) : Charted c M B := by
  obtain ⟨ι,_,_,v,f,hp,hf,ha⟩ := h
  exact ⟨ι,_,_,v,f,hp,hf,he.symm.trans ha⟩

theorem coefficient {a : Ang d → ℝ} (ha : AnalyticAt ℝ a c) (hb : Coefficient c a) :
    Charted c M (fun p => a p.2) :=
  ⟨Empty,inferInstance,inferInstance,Empty.elim,fun p => a p.1,fun i => i.elim,
    .coeffTerm ha hb,EventuallyEq.rfl⟩

theorem rat (q : ℚ) : Charted c M (fun _ => q) := coefficient analyticAt_const (.rat q)
theorem zero : Charted c M 0 := coefficient analyticAt_const .zero
theorem one : Charted c M 1 := coefficient analyticAt_const .one

theorem sinAngle (i : Fin d) : Charted c M (fun p => Real.sin (p.2 i)) :=
  coefficient (Real.analyticAt_sin.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).analyticAt c)) (.sinAngle i)

theorem cosAngle (i : Fin d) : Charted c M (fun p => Real.cos (p.2 i)) :=
  coefficient (Real.analyticAt_cos.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).analyticAt c)) (.cosAngle i)

theorem small {b : V} (hb : 0 < b) : Charted c M (M b) :=
  ⟨Unit,inferInstance,inferInstance,fun _ => b,fun p => p.2 (),fun _ => hb,
    .coord (),EventuallyEq.rfl⟩

theorem binary (ha : Charted c M A) (hb : Charted c M B) (op : ℝ → ℝ → ℝ)
    (hop : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {f g : FunctionOn d ι},
      Constructed c f → Constructed c g → Constructed c (fun p => op (f p) (g p))) :
    Charted c M (fun p => op (A p) (B p)) := by
  obtain ⟨ι,_,_,v,f,hp,hf,he⟩ := ha
  obtain ⟨κ,_,_,w,g,hq,hg,hh⟩ := hb
  refine ⟨ι ⊕ κ,inferInstance,inferInstance,Sum.elim v w,_,Sum.rec hp hq,
    hop (hf.project Sum.inl) (hg.project Sum.inr),?_⟩
  exact (he.and hh).mono fun _ h => congrArg₂ op h.1 h.2

theorem add (ha : Charted c M A) (hb : Charted c M B) : Charted c M (A+B) :=
  ha.binary hb (·+·) fun hf hg => hf.add hg

theorem sub (ha : Charted c M A) (hb : Charted c M B) : Charted c M (A-B) :=
  ha.binary hb (·-·) fun hf hg => hf.sub hg

theorem neg (ha : Charted c M A) : Charted c M (-A) := by simpa using zero.sub ha

theorem mul (ha : Charted c M A) (hb : Charted c M B) : Charted c M (A*B) :=
  ha.binary hb (·*·) fun hf hg => hf.mul hg

theorem unary (ha : Charted c M A) (op : ℝ → ℝ)
    (hop : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι},
      Constructed c f → Constructed c (fun p => op (f p))) :
    Charted c M (fun p => op (A p)) := by
  obtain ⟨ι,_,_,v,f,hp,hf,he⟩ := ha
  exact ⟨ι,_,_,v,_,hp,hop hf,he.mono fun _ h => congrArg op h⟩

theorem sin (ha : Charted c M A) : Charted c M (fun p => Real.sin (A p)) :=
  ha.unary _ fun hf => hf.sin

theorem cos (ha : Charted c M A) : Charted c M (fun p => Real.cos (A p)) :=
  ha.unary _ fun hf => hf.cos

theorem exp (ha : Charted c M A) : Charted c M (fun p => Real.exp (A p)) :=
  ha.unary _ fun hf => hf.exp

theorem extend [Zero W] [LT W] {N : W → Term d} (h : Charted c M A) (he : Extends M N) :
    Charted c N A := by
  obtain ⟨ι,_,_,v,f,hp,hf,ha⟩ := h
  choose w hw heq using fun i => he (v i)
  refine ⟨ι,_,_,w,f,fun i => hw i (hp i),hf,ha.trans ?_⟩
  exact Eventually.of_forall fun p => congrArg (fun z => f (p.2,z))
    (funext fun i => congrFun (heq i) p)

end Charted

theorem Rep.extend [Zero W] [LT W] {N : W → Term d} (h : Rep c M A) (he : Extends M N) :
    Rep c N A := by
  obtain ⟨b,C,hC,hA⟩ := h
  obtain ⟨w,_,hw⟩ := he b
  rw [hw] at hA
  exact ⟨w,C,hC.extend he,hA⟩

end Scalar.Tail.Asymptotic
