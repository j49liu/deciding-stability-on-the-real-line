import Scalar.TubeLower

/-!
# Completeness at generic angle centers

At a fixed height the only recursive searches are for the exponents
of the scales. Their domains and required lower bounds are certified
at smaller heights. The raw chart itself needs just one germ identity.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

namespace Context
variable {d h k m : ℕ} {c : Ang d} {a : MExpr} {X : Context c}

theorem factor_stage (ih : ∀ j < h, X.Stage j) (ha : X.Verified 0 a)
    (hk : Mode k) (hn : Need c k (value a))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : ℚ} {H : Term d} {r : ι → ℚ} {E : ι → Term d} {f : FunctionOn d ι}
    (hH : H ∈ available c Set.univ h) (hh : H=0 ∨ Grows c H ∨ Grows c (-H))
    (hE : ∀ i, E i ∈ available c Set.univ h) (hr : ∀ i, SmallScale c (r i) (E i))
    (hf : Constructed c f) (hz : f (c,0) ≠ 0)
    (he : ∀ᶠ p in tube c, value a p = scale q H p * f (p.2,fun i => scale (r i) (E i) p)) :
    X.Verified k a := by
  let F : Term d := fun p => f (p.2,fun i => scale (r i) (E i) p)
  have ht : Tendsto F (tube c) (𝓝 (f (c,0))) :=
    hf.analytic.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => scale_small (hr i)))
  have he' : value a =ᶠ[tube c] scale q H * F := he
  have hp := hn.permits hk he' hz ht
  have hs (hk' : k = 3) : SmallScale c q H := (hk' ▸ hn : Need c 3 _).smallScale hh he' hz ht
  have hl (hk' : k = 4) : LargeScale c q H := (hk' ▸ hn : Need c 4 _).largeScale hh he' ht
  obtain ⟨n,e,v,b,gs,hchart,hg,hb,hraw⟩ := X.C.complete hf
  have hall : ∀ᶠ m in multiples, ∀ i, ∃ u, X.ScalarScale m (r i) (E i) u :=
    eventually_all.mpr fun i => scale_lower _ ih (hE i)
  obtain ⟨m,hm,⟨u,hu⟩,hargs⟩ :=
    (multiples_pos.and ((scale_lower q ih hH).and hall)).exists
  choose g hg' using hargs
  let s := List.ofFn (g ∘ e)
  have hlen : s.length = n := List.length_ofFn
  have hready : X.Ready k u s := by
    refine ⟨hu.pos,fun h => hu.small (hs h),fun h => hu.large (hl h),?_⟩
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨(hg' _).pos,(hg' _).small (hr _)⟩
  have hreal := (hready.smallArgs.realize hlen
    (f := fun p => f (p.1,p.2 ∘ e.symm)) hraw).2
  have hu' : ∀ᶠ p in tube c, ∀ i, value (g i) p = scale (r i) (E i) (retime m p) :=
    eventually_all.mpr fun i => (hg' i).eq
  have hval : value (plug d s v) =ᶠ[tube c] F ∘ retime m := by
    filter_upwards [hreal,hu'] with p hv hw
    rw [hv]
    apply congrArg (fun z => f (p.2,z))
    funext i
    simp [args,s,List.getD_eq_getElem?_getD,hw]
  refine Verified.descend hm (X.verify_chart hready (ha.retime hm)
    (by rw [hlen]; exact hchart) hg (hb ▸ hp) ?_)
  rw [rescale_value]
  filter_upwards [(retime_tends hm).eventually he',hu.eq,hval] with p hp hu' hv
  exact hp.trans (congrArg₂ (· * ·) hu'.symm hv.symm)

theorem stage (X : Context c) (hc : Good c) (h : ℕ) : X.Stage h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro a k ht ha hk hn
    rcases ht.exact_chart hc with hz|⟨ι,fi,de,q,H,r,E,f,hH,hh,hE,hr,_,hf,hz,he⟩
    · by_cases hk' : k = 3
      · subst k
        exact ha.zero hz
      · obtain ⟨p,hp,hp'⟩ := (hz.and (hn.nonzero (by unfold Mode at hk; omega))).exists
        exact (hp' hp).elim
    · exact factor_stage ih ha hk hn hH hh hE hr hf hz he

theorem domain (X : Context c) (hc : Good c) (ha : Domain c a)
    (hd : ∀ b ∈ denoms a, ∃ j, Tame c j (value b)) : X.Verified 0 a := by
  apply domain_by_denominators ha
  intro b hb _ hv hn
  obtain ⟨j,hj⟩ := hd b hb
  exact X.stage hc j hj hv (Or.inl rfl) ⟨fun _ => hn,by simp,by simp,by simp⟩

theorem complete (X : Context c) (hc : Good c)
    (ht : ∀ b ∈ a :: denoms a, ∃ j, Tame c j (value b))
    (hk : k = 0 ∨ Mode k) (ha : Domain c a) (hn : Need c k (value a)) :
    X.Verified k a := by
  rw [List.forall_mem_cons] at ht
  obtain ⟨⟨j,hj⟩,hd⟩ := ht
  have hv := X.domain hc ha hd
  rcases hk with rfl|hk
  · exact hv
  · exact X.stage hc j hj hv hk hn

end Context
end Scalar.Tail.Tubes
