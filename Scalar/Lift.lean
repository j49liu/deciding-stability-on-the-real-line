import Scalar.LiftPlans
import Scalar.LiftExistence

/-!
# Deciding the sign of an eventually nonzero expression

The search enumerates all triangular systems and all integer shifts. A
certificate combines positivity on a tube and arbitrarily late visits to
its base. The inserted phases are needed only to prove completeness.
-/

namespace Scalar.Tail.Insertion
open Filter Asymptotic

variable {chk : TubeChecks}

namespace Program
open Search Primrec

abbrev Trial := Raw × ℕ × RBox × RBox

def Pass (chk : TubeChecks) (p : Request → Prop) (n : ℕ) (x : Trial) :=
  let s := clean x.1
  let y := run s x.2.1
  y.1 = n ∧ chk.ok ([],[y.2.1],[],x.2.2.1,x.2.2.2) ∧ p (s,x.2.2.2)

def Success (chk : TubeChecks) (p : Request → Prop) (n : ℕ) := ∃ x, Pass chk p n x

theorem success_re {p : Request → Prop} (hp : REPred p) :
    REPred (Success chk p) := by
  have hs : Primrec fun x : ℕ × Trial => clean x.2.1 := clean_pr.comp (fst.comp snd)
  have hy := run_pr.comp hs (fst.comp (snd.comp snd))
  have hb : Primrec fun x : ℕ × Trial => x.2.2.2 := snd.comp (snd.comp snd)
  have hv : Primrec fun x : ℕ × Trial => (([] : List ℕ),
      [(run (clean x.2.1) x.2.2.1).2.1],([] : List ℕ),x.2.2.2.1,x.2.2.2.2) :=
    (const []).pair ((list_cons.comp (fst.comp (snd.comp hy)) (const [])).pair
      ((const []).pair hb))
  apply someP (P := Pass chk p)
  exact both (Primrec.eq.comp (fst.comp hy) fst).computablePred.to_re
    (both (pre chk.re hv) (pre hp (hs.pair (snd.comp hb))))

variable {p : Request → Prop}
    (he : ∀ s W, (p (sysCode s,W) → Visits s W) ∧
      (∀ w, Admissible s w → PrefixGood chk s w → inBox w W → p (sysCode s,W)))

include he in
theorem success_sound {a : Expr} (ha : Promise a) (h : Success chk p a.code) :
    Positive a := by
  obtain ⟨⟨r,n,U,W⟩,h⟩ := h
  obtain ⟨s,hs⟩ := clean_valid r
  simp only [Pass,hs] at h
  obtain ⟨b,x,hb,h₁,h₂⟩ := run_sound s n
  have hab := Expr.code_injective (h₁.symm.trans h.1)
  subst b
  have hok : chk.ok (guardCode [] [x] [] U W) := by
    simpa only [guardCode,List.map_nil,List.map_cons,h₂] using h.2.1
  obtain ⟨_,hu⟩ := chk.sound _ _ _ _ _ hok
  refine (sign_dichotomy ha).resolve_right (fun hn => ?_)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hu 1 one_pos).and hn)
  obtain ⟨t,ht,w,hw,hW⟩ := (he s W).1 h.2.2 M
  have hp := ((hM _ ht).1 w hW).2.1 x List.mem_cons_self
  rw [hb.agree hw] at hp
  exact (hM _ ht).2.not_ge hp.2.le

include he in
theorem success_complete (E : Engine chk) {a : Expr} (ha : Promise a) (h : Positive a) :
    Success chk p a.code := by
  obtain ⟨s,w,x,hv,hr,hx⟩ := E.representative a (ha.mono fun _ h => h.1)
  obtain ⟨U,hU⟩ := box_exists w
  have hj : Joint [] [x] [] w := by
    intro c _
    filter_upwards [hx.2,hv.positive hr hx h] with p hd hp
    rw [Guards,point_env]
    exact ⟨fun _ hm => by simp at hm,fun b hb =>
      (List.mem_singleton.mp hb).symm ▸ (show x.Defined (env p) ∧ 0 < x.eval (env p) from ⟨hd,hp⟩),
      fun _ hm => by simp at hm⟩
  obtain ⟨W,hW,hok⟩ := chk.complete w hv.gen [] [x] [] U hU hj
    (by simp [TameList]) (by simpa [TameList] using hx.1) (by simp [TameList])
  obtain ⟨n,hn⟩ := run_complete hr
  refine ⟨(sysCode s,n,U,W),?_⟩
  simp only [Pass,clean_spec,hn]
  exact ⟨trivial,hok,(he s W).2 w hv.adm hv.pre hW⟩

end Program

open Program

theorem Engine.positive_re (E : Engine chk) :
    ∃ P : ℕ → Prop, REPred P ∧ ∀ a, Promise a → (P a.code ↔ Positive a) := by
  obtain ⟨p,hp,he⟩ := visit_search chk
  exact ⟨Success chk p,success_re hp,fun _ ha => ⟨success_sound he ha,success_complete he E ha⟩⟩

theorem Engine.solves (E : Engine chk) : Solves Promise Positive := by
  obtain ⟨P,hP,he⟩ := E.positive_re
  let f (n : ℕ) := Expr.Compiler.bin 3 (Expr.nat 0).code n
  have hf : Primrec f := (Expr.Compiler.bin_pr 3).comp (.const _) .id
  apply solves_of_searches hP (Search.pre hP hf)
  intro a ha
  have hn : Promise (.sub (.nat 0) a) := by
    filter_upwards [ha] with t ht
    exact ⟨⟨trivial,ht.1⟩,by simpa [Expr.eval] using ht.2⟩
  refine ⟨he a ha,(he _ hn).trans ?_⟩
  rw [← negative_iff ha]
  simp [Positive,Negative,Expr.eval]

end Scalar.Tail.Insertion
