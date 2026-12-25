import Scalar.RelationColumns
import Scalar.ChartSubst

/-!
# Pointwise comparison of the exponents of closed terms

Substituting zero for every variable gives a constant germ. Its
identity test is the pointwise zero test needed by the grouping
algorithm. A single time budget eventually suffices for all pairs.
-/

noncomputable section
namespace Scalar.Relations
open Scalar.Germ Filter Topology Nat.Partrec Nat.Partrec.Code
open Tail.Asymptotic.Face
open scoped Tail.Tubes

def AtZero (c : Code) := ∀ a : MExpr, a.Defined 0 →
  ∃ b, b ∈ c.eval a.code ∧ (b = 1 ↔ a.eval 0 = 0)

theorem at_zero (sc : Schanuel) : ∃ c, AtZero c := by
  obtain ⟨c,hc⟩ := sc.multiGerm
  let g (n : ℕ) := (paste [] ((Encodable.decode (α := MExpr) n).getD default)).code
  have hg : Primrec g := Tail.Tubes.code_pr.comp
    (paste_pr.comp (.const []) (Primrec.option_getD_default.comp Primrec.decode))
  have hm := eval_part.comp (.const c) hg.to_comp
  obtain ⟨z,hz⟩ := exists_code.mp (Partrec.nat_iff.mp hm)
  refine ⟨z,fun a ha => ?_⟩
  have he (x : MExpr.Point) : replaceEnv [] x = 0 := by
    ext i
    simp [replaceEnv,List.getD_eq_getElem?_getD,MExpr.eval]
  have hd := (paste_equiv a (by simp) (he 0)).1.mpr ha
  obtain ⟨b,hb,hb'⟩ := hc _ _ hd
  have hg' : g a.code = (paste [] a).code := by
    change g (Encodable.encode a) = _
    simp [g]
  rw [hz]
  change ∃ b, b ∈ c.eval (g a.code) ∧ (b = 1 ↔ a.eval 0 = 0)
  rw [hg']
  exact ⟨b,hb,by simpa [paste_eval,he] using hb'⟩

private theorem query_ok {c : Code} {d x y : ℕ} (hc : AtZero c)
    (hx : Small 0 d x) (hy : Small 0 d y) :
    (∀ᶠ t in atTop, (query c t x y).isSome = true) ∧
    ∀ t, (query c t x y).isSome = true →
      (query c t x y = some 1 ↔ realVal 0 x = realVal 0 y) := by
  by_cases hn : x = y
  · subst y
    simp [query]
  let a := MExpr.sub (readMulti x) (readMulti y)
  have he : a.code = minus x y := by
    rw [show a.code = minus (readMulti x).code (readMulti y).code from rfl,hx.decode.1,hy.decode.1]
  obtain ⟨b,hb,h₀⟩ := hc a ⟨hx.decode.2.1,hy.decode.2.1⟩
  rw [he] at hb
  simp only [query,ite_eq_right hn]
  constructor
  · obtain ⟨k,hk⟩ := evaln_complete.mp hb
    filter_upwards [eventually_ge_atTop k] with t ht
    rw [Option.mem_def.mp (evaln_mono ht hk)]
    rfl
  · intro t ht
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    have hmem : v ∈ evaln t c (minus x y) := Option.mem_def.mpr hv
    rw [hv,Part.mem_unique (evaln_sound hmem) hb,Option.some.injEq,h₀]
    simp only [a,MExpr.eval,sub_eq_zero,realVal]

theorem ready_ok {c : Code} {d : ℕ} {s : Terms} (hc : AtZero c) (hs : Below 0 d s) :
    ∀ᶠ t in atTop, ready c t s = true := by
  simp only [ready,List.all_eq_true,compared,Bool.and_eq_true]
  apply (eventually_all_finite s.finite_toSet).mpr
  intro u hu
  apply (eventually_all_finite s.finite_toSet).mpr
  intro v hv
  exact (query_ok hc (hs u hu).1 (hs v hv).1).1.and
    (query_ok hc (hs u hu).2 (hs v hv).2).1

theorem agree_ok {c : Code} {t d : ℕ} {s : Terms} {u v : Atom}
    (hc : AtZero c) (hs : Below 0 d s) (ht : ready c t s = true) (hu : u ∈ s) (hv : v ∈ s) :
    agree c t u v = true ↔ arg 0 u = arg 0 v := by
  simp only [ready,List.all_eq_true,compared,Bool.and_eq_true] at ht
  obtain ⟨h₁,h₂⟩ := ht u hu v hv
  have hx := (query_ok hc (hs u hu).1 (hs v hv).1).2 t h₁
  have hy := (query_ok hc (hs u hu).2 (hs v hv).2).2 t h₂
  simp only [agree,Bool.and_eq_true,decide_eq_true_eq,arg_eq,hx,hy]

end Scalar.Relations
