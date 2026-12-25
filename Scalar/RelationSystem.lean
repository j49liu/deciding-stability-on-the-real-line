import Scalar.RelationRows
import Scalar.RelationGroups
import Scalar.RelationQuery

/-! Reduction of the rational relation space to finitely many integer equations. -/
noncomputable section
namespace Scalar.Relations
open Scalar.Germ Filter Nat.Partrec Complex

variable {c : Code} {t d : ℕ}

theorem real_system (sc : Schanuel) (hc : AtZero c) (l : List Expr) (h : Correct l d)
    (hr : ready c t (col l).1.flatten = true) {n : ℕ} (hn : l.length = n)
    (q : Fin n → ℚ) :
    annihilates n (rows c t (col l).1) q ↔
      (∑ i, (q i : ℝ) * (l.get (i.cast hn.symm)).eval 0) = 0 := by
  subst n
  have he (i : Fin l.length) (a : Atom) (ha : a ∈ R l i) : a ∈ (col l).1.flatten :=
    List.mem_flatten.mpr ⟨_,h.mem i,ha⟩
  rw [rows_iff h q (fun _ hu _ hv => agree_ok hc h.below hr hu hv),← grouped_relation sc _ _ he q]
  simp only [h.eq,← mul_assoc,← Finset.sum_mul,mul_eq_zero,h.nz,or_false,Fin.cast_refl]
  rw [← Complex.ofReal_eq_zero]
  simp

abbrev Input := List (Expr × Expr)
abbrev Data := List (ℕ × ℕ)
def codes (l : Input) : Data := l.map fun p => (p.1.code,p.2.code)
def defined (l : Input) := ∀ p ∈ l, p.1.Defined 0 ∧ p.2.Defined 0
def number (p : Expr × Expr) : ℂ := p.1.eval 0 + (p.2.eval 0 : ℂ) * I
def relation (l : Input) (q : Fin l.length → ℚ) := (∑ i, (q i : ℂ) * number (l.get i)) = 0

def table (l : Data) :=
  ((common (l.map Prod.fst)).1,(common (l.map Prod.snd)).1)

def check (c : Code) (l : Data) (t : ℕ) :=
  ready c t (table l).1.flatten = true ∧ ready c t (table l).2.flatten = true

def system (c : Code) (l : Data) (t : ℕ) :=
  rows c t (table l).1 ++ rows c t (table l).2

variable {l : Input}
theorem cols_eq (l : Input) :
    table (codes l) = ((col (l.map Prod.fst)).1,(col (l.map Prod.snd)).1) := by
  simp [table,codes,col,List.map_map,Function.comp_def]

theorem available (hc : AtZero c) (hl : defined l) : ∃ t, check c (codes l) t := by
  obtain ⟨d,hd⟩ := common_ok (l.map Prod.fst) (by
    intro a ha; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact (hl _ hp).1)
  obtain ⟨e,he⟩ := common_ok (l.map Prod.snd) (by
    intro a ha; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact (hl _ hp).2)
  unfold check
  rw [cols_eq]
  exact ((ready_ok hc hd.below).and (ready_ok hc he.below)).exists

theorem system_ok (sc : Schanuel) (hc : AtZero c) (hl : defined l) (ht : check c (codes l) t) :
    (∀ r ∈ system c (codes l) t, r.length = l.length) ∧
    ∀ q, annihilates l.length (system c (codes l) t) q ↔ relation l q := by
  obtain ⟨d,hd⟩ := common_ok (l.map Prod.fst) (by
    intro a ha; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact (hl _ hp).1)
  obtain ⟨e,he⟩ := common_ok (l.map Prod.snd) (by
    intro a ha; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact (hl _ hp).2)
  simp only [check,system,cols_eq] at ht ⊢
  constructor
  · rw [List.forall_mem_append]
    exact ⟨fun r hr => (row_length hd r hr).trans (List.length_map _),
      fun r hr => (row_length he r hr).trans (List.length_map _)⟩
  intro q
  have hr := real_system sc hc _ hd ht.1 (List.length_map _) q
  have hi := real_system sc hc _ he ht.2 (List.length_map _) q
  simp only [annihilates] at hr hi ⊢
  rw [List.forall_mem_append,hr,hi,relation,Complex.ext_iff]
  simp [number,Complex.re_sum,Complex.im_sum]

end Scalar.Relations
