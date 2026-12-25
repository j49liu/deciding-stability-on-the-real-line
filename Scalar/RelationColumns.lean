import Scalar.Germ
import Scalar.NullspaceProgram

/-!
# Clearing the denominators of a list of closed terms

Each expression denotes its value at the zero argument. Complex
constants are represented below by pairs of real expressions.
-/
noncomputable section
namespace Scalar.Relations
open Scalar.Germ Filter Topology Primrec

abbrev Columns := List Terms × Terms
def prepend (n : ℕ) (T : Columns) : Columns :=
  let f := compile n
  (cross f.1 T.2 :: T.1.map (cross f.2),cross f.2 T.2)

def common (l : List ℕ) := l.foldr prepend ([],copies 1)

theorem common_pr : Primrec common := by
  have he : Primrec₂ prepend := by
    have hc := compile_primrec.comp (fst (α := ℕ) (β := Columns))
    exact ((list_cons.comp (cross_primrec.comp (fst.comp hc) (snd.comp snd))
      (list_map (fst.comp snd) (cross_primrec.comp ((snd.comp hc).comp fst) snd).to₂)).pair
      (cross_primrec.comp (snd.comp hc) (snd.comp snd))).to₂
  exact list_foldr .id (const _) (he.comp (fst.comp snd) (snd.comp snd)).to₂

def Ok (l : List Expr) := ∀ a ∈ l, a.Defined 0
def col (l : List Expr) := common (l.map Expr.code)
def R (l : List Expr) (i : ℕ) := (col l).1.getD i []

structure Correct (l : List Expr) (d : ℕ) : Prop where
  len : (col l).1.length = l.length
  den : Below 0 d (col l).2
  nz : total 0 (col l).2 ≠ 0
  num : ∀ i : Fin l.length, Below 0 d (R l i)
  eq : ∀ i : Fin l.length, total 0 (R l i) = ((l.get i).eval 0 : ℂ) * total 0 (col l).2

theorem common_ok (l : List Expr) (hl : Ok l) : ∃ d, Correct l d := by
  induction l with
  | nil =>
    obtain ⟨h1,h2⟩ := copies_spec 0 1 0
    exact ⟨0,rfl,h1,by change total 0 (copies 1) ≠ 0; rw [h2]; norm_num,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons a l ih =>
    obtain ⟨d,h⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    let k := max d (depth a.multi)
    have hA : Rep 0 k (compile a.code) (a.eval 0 : ℂ) := by
      rw [← Expr.multi_code,compile_code]
      simpa using (expand_spec a.multi (r := 0) ((a.multi_defined _).mpr
        (hl _ List.mem_cons_self))).mono (le_max_right d _)
    have hh := cross_spec hA.den (h.den.mono (le_max_left _ _))
    have hn := cross_spec hA.num (h.den.mono (le_max_left _ _))
    have hC : col (a::l) = prepend a.code (col l) := rfl
    have h0 : R (a::l) 0 = cross (compile a.code).1 (col l).2 := rfl
    have hs (i : Fin l.length) :
        R (a::l) (i.val+1) = cross (compile a.code).2 (R l i) := by
      have hi : i.val < (col l).1.length := h.len.symm ▸ i.isLt
      simp [R,hC,prepend,List.getD_eq_getElem?_getD,hi]
    have hv (i : Fin l.length) := cross_spec hA.den ((h.num i).mono (le_max_left d _))
    have hd : total 0 (col (a::l)).2 = total 0 (compile a.code).2 * total 0 (col l).2 := hh.2
    refine ⟨k,by simp [hC,prepend,h.len],hh.1,hd.symm ▸ mul_ne_zero hA.nz h.nz,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hn.1
      | succ i => change Below 0 k (R (a::l) (i.val+1)); rw [hs]; exact (hv i).1
    · intro i
      rw [hd]
      cases i using Fin.cases with
      | zero =>
        change total 0 (R (a::l) 0) = (a.eval 0 : ℂ) * _
        rw [h0,hn.2,hA.eq]; ring
      | succ i =>
        change total 0 (R (a::l) (i.val+1)) = ((l.get i).eval 0 : ℂ) * _
        rw [hs,(hv i).2,h.eq i]; ring

theorem Correct.mem {l : List Expr} {d : ℕ} (h : Correct l d) (i : Fin l.length) :
    R l i ∈ (col l).1 := by
  have hi : i.val < (col l).1.length := h.len.symm ▸ i.isLt
  simp [R,List.getD_eq_getElem?_getD,hi]

theorem Correct.below {l : List Expr} {d : ℕ} (h : Correct l d) :
    Below 0 d (col l).1.flatten := by
  intro u hu
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp hu
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
  apply h.num ⟨i,by rwa [← h.len]⟩
  simpa [R,List.getD_eq_getElem?_getD,hi] using hv

end Scalar.Relations
