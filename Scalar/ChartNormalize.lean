import Scalar.ChartForms

/-!
# Extracting exact monomials from tame expressions

The angular coefficient is elementary and controls the joint limit for
every nearby center. At a generic center the leading coefficient does
not vanish, so the factor left after cancellation is invertible.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Chart
open scoped Topology

variable {d : ℕ} {c : Ang d} {V : Type} [AddCommGroup V] [LinearOrder V]
  [Module ℚ V] {M : V → Term d} {A B : Term d}

structure Scales (c : Ang d) (M : V → Term d) : Prop extends Realizes (tube c) M where
  basis : ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℚ V), Monomial.Pos b
  near : ∀ v, 0 < v → ∀ᶠ y in 𝓝 c, Tendsto (M v) (tube y) (𝓝 0)
  grows : ∀ v, v < 0 → Grows c (M v)

def NonzeroLimit (c : Ang d) (A : Term d) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ Tendsto A (tube c) (𝓝 a)

theorem Scales.joint (hm : Scales c M) {ι : Type} [Fintype ι] {v : ι → V}
    (hv : ∀ i, 0 < v i) :
    ∀ᶠ y in 𝓝 c, Tendsto (fun p : Point d => (p.2, inputs M v p)) (tube y) (𝓝 (y,0)) := by
  have h : ∀ᶠ y in 𝓝 c, ∀ i, Tendsto (M (v i)) (tube y) (𝓝 0) :=
    eventually_all.mpr fun i => hm.near _ (hv i)
  filter_upwards [h] with y hy
  exact tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr hy)

theorem Charted.limit (ha : Charted c M A) (hm : Scales c M) :
    ∃ a : Ang d → ℝ, Coefficient c a ∧ AnalyticAt ℝ a c ∧
      ∀ᶠ y in 𝓝 c, Tendsto A (tube y) (𝓝 (a y)) := by
  obtain ⟨ι,_,_,v,f,hv,hf,he⟩ := ha
  refine ⟨_,hf.coeff,hf.analytic.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,?_⟩
  have ht : Tendsto (fun y : Ang d => (y,(0 : Variables ι))) (𝓝 c) (𝓝 (c,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hm.joint hv, tube_near he, ht.eventually hf.analytic.eventually_analyticAt]
    with y hy hy' hy''
  exact (hy''.continuousAt.tendsto.comp hy).congr' (EventuallyEq.symm hy')

theorem Charted.bounded (ha : Charted c M A) (hm : Scales c M) : Bounded c A := by
  obtain ⟨_,_,_,h⟩ := ha.limit hm
  exact .of_tendsto h.self_of_nhds

theorem Charted.inv (ha : Charted c M A) (hm : Scales c M) (hn : NonzeroLimit c A) :
    Charted c M A⁻¹ := by
  obtain ⟨ι,_,_,v,f,hv,hf,he⟩ := ha
  obtain ⟨a,ha,ht⟩ := hn
  have heq : f (c,0) = a := tendsto_nhds_unique
    (hf.analytic.continuousAt.tendsto.comp (hm.joint hv).self_of_nhds) (ht.congr' he)
  refine ⟨ι,_,_,v,f⁻¹,hv,hf.inv (heq ▸ ha),?_⟩
  exact he.mono fun _ h => congrArg Inv.inv h

variable [IsOrderedAddMonoid V] [PosSMulMono ℚ V]

def Normalized (c : Ang d) (M : V → Term d) (A : Term d) : Prop :=
  (A =ᶠ[tube c] 0) ∨ ∃ b C, Charted c M C ∧ NonzeroLimit c C ∧ A =ᶠ[tube c] M b * C

theorem Charted.normalize (ha : Charted c M A) (hc : Good c) (hm : Scales c M) :
    Normalized c M A := by
  classical
  obtain ⟨κ,_,_,u,f,hu,hf,he⟩ := ha
  obtain ⟨ι,_,b,hb⟩ := hm.basis
  obtain ⟨v,n,_,hp,hs,hn,hv⟩ := hm.refine b hb u hu
  have hg : Constructed c (substitute n f) := hf.substitute fun i => (hn i).1
  obtain ⟨a,ha,hg',he'⟩ := hg.generic hc
  have heq : A =ᶠ[tube c] fun x => value a (x.2,inputs M v x) :=
    he.trans ((show (fun x => f (x.2,inputs M u x)) =ᶠ[tube c]
      fun x => substitute n f (x.2,inputs M v x) from
      hv.mono fun x hx => congrArg (fun z => f (x.2,z)) (funext hx)).trans
      ((hm.joint hp).self_of_nhds.eventually he'))
  rcases ha.extract hg' hs (show Tendsto Prod.snd (tube c) (𝓝 c) from tendsto_snd) with
    hz | ⟨β,hβ,_,_⟩
  · exact Or.inl (heq.mono fun _ hx => hx.trans (hz _))
  right
  let s := (minima a).erase β
  obtain ⟨q,hq,hr⟩ := hβ.positive_ratios hm.toRealizes
  let r := Sum.elim v q
  have hr' : ∀ i, 0 < r i := Sum.rec hp hq
  let g := bundle (Chart.factor a β)
  have hg'' : Constructed c g := Constructed.factor ha (hg.congr he') β
  let C : Term d := fun p => g (p.2,inputs M r p)
  refine ⟨weight v β,C,⟨ι ⊕ ↥s,inferInstance,inferInstance,r,g,hr',hg'',EventuallyEq.rfl⟩,
    ⟨g (c,0),?_,hg''.analytic.continuousAt.tendsto.comp (hm.joint hr').self_of_nhds⟩,?_⟩
  · exact fun h => hβ.nonzero (hβ.center.symm.trans h)
  · filter_upwards [heq,hβ.factor,hr,hm.monomial v β] with x hx hfac hrat hmon
    rw [Pi.mul_apply,hx,hfac,hrat,hmon]
    rfl

theorem Rep.normalize (ha : Rep c M A) (hc : Good c) (hm : Scales c M) :
    Normalized c M A := by
  obtain ⟨b,C,hC,he⟩ := ha
  rcases hC.normalize hc hm with hz|⟨w,D,hD,hl,hf⟩
  · left
    filter_upwards [he,hz] with p hp hz'
    simp [hp,hz']
  · right
    refine ⟨b+w,D,hD,hl,?_⟩
    filter_upwards [he,hf,hm.add b w] with p hp hp' hbw
    simp [hp,hp',hbw,mul_assoc]

end Scalar.Tail.Asymptotic
