import Scalar.ChartRulesPR
import Scalar.ChartNumbering

/-!
# Certified ordinary formulas for analytic charts

Under Schanuel's hypothesis there is a recursively enumerable family
of valid chart comparisons. Every constructed chart has such data at
its center, and every comparison supplies an analytic representative
at each angle where its finite list of guards is defined.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter
open scoped Topology Tubes

namespace Face
open Primrec

abbrev Export := ℕ × ℕ × Body

def data (x : Export) : ChartCode :=
  (x.1,x.2.1,x.2.2.1.code,x.2.2.2.1.code,x.2.2.2.2.map MExpr.code)

def corner (x : Export) : Row := (x.1,x.2.1,List.range x.2.1,x.2.2)

def accepted (T : Identities) : ChartCode → Prop :=
  generated data (fun x => Valid T (corner x))

theorem accepted_re (T : Identities) : REPred (accepted T) := by
  have hcorner : Primrec corner := fst.pair ((fst.comp snd).pair
    ((list_range.comp (fst.comp snd)).pair (snd.comp snd)))
  have hdata : Primrec data := by
    have h : Primrec (fun x : Export => x.2.2) := snd.comp snd
    exact fst.pair ((fst.comp snd).pair ((Tubes.code_pr.comp (fst.comp h)).pair
      ((Tubes.code_pr.comp (fst.comp (snd.comp h))).pair
        (list_map (snd.comp (snd.comp h)) (Tubes.code_pr.comp snd).to₂))))
  exact generated_re hdata (Search.pre (valid_re T) hcorner)

theorem accepts {T : Identities} {d n : ℕ} {a b : MExpr} {gs : List MExpr} :
    accepted T (d,n,a.code,b.code,gs.map MExpr.code) ↔
      Valid T (d,n,List.range n,a,b,gs) := by
  constructor
  · rintro ⟨⟨d',n',a',b',gs'⟩,h,he⟩
    simp only [data,Prod.mk.injEq,MExpr.code_injective.eq_iff,
      (List.map_injective_iff.mpr MExpr.code_injective).eq_iff] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact h
  · exact fun h => ⟨(d,n,a,b,gs),h,rfl⟩

def tests (T : Identities) : ChartTests where
  chartTest := accepted T
  re := accepted_re T
  valid := by
    rintro d n a b gs ⟨⟨d',n',A,B,g⟩,_,he⟩
    simp only [data,Prod.mk.injEq] at he
    exact ⟨A,B,g,he.2.2⟩
  sound := by
    intro d n a b gs ht c hg
    obtain ⟨f,hf,ha,hb⟩ := (accepts.mp ht).correct c hg
    refine ⟨hb.center.1,f,hf.continuousAt,hb.center.2,?_⟩
    exact ha.mono fun _ h hp => h (on_empty.mpr hp)
  complete := by
    intro ι hι hi d c f hf
    let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    have hw : Witness T c (relabel e f) := (all_constructed hf e 1).1
    obtain ⟨a,ha,hh⟩ := hw.certificate
    obtain ⟨b,gs,hb,hg⟩ := hh (List.range n)
    have hz := (hb.correct.get hg hw.analytic ha).center
    refine ⟨n,e,a,b,gs,accepts.mpr hb,hg,hz.2,?_⟩
    exact ha.mono fun _ h hp => h (on_empty.mpr hp)

end Face

def chartTests (sc : Schanuel) : ChartTests := Face.tests (Face.identities sc).some

end Scalar.Tail.Asymptotic
