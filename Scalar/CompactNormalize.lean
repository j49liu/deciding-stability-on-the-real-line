import Scalar.CompactDerivative

/-!
# An effective enumeration of all expression codes

Every natural number is interpreted as a syntax tree. Out-of-range
child pointers use the constant zero. The operation fixes genuine codes.
-/

namespace Scalar.Expr.Compiler

open Nat

private def normOps : Ops ℕ :=
  ⟨pair 0, var.code, bin 2, bin 3, bin 4, bin 5, pair 6, pair 7⟩

def normalize := normOps.run

theorem normalize_pr : Primrec normalize :=
  Ops.run_primrec (o := normOps)
    ⟨tag_pr 0,bin_pr 2,bin_pr 3,bin_pr 4,bin_pr 5,tag_pr 6,tag_pr 7⟩

theorem normalize_code (a : Expr) : normalize a.code = a.code := by
  rw [normalize, Ops.run_code]
  induction a <;> simp only [fold, *] <;> rfl

private theorem good_entry (n : ℕ) (h : ∀ k ∈ normOps.table n, ∃ a : Expr, a.code = k) :
    ∃ a : Expr, a.code = normalize n := by
  let l := normOps.table n
  let c := l.length.unpair
  let p := c.2.unpair
  let get (i : ℕ) := l[i]?.getD 0
  have hg (i : ℕ) : ∃ a : Expr, a.code = get i := by
    unfold get
    cases he : l[i]? with
    | none => exact ⟨.nat 0,rfl⟩
    | some k => exact h k (List.mem_of_getElem? he)
  obtain ⟨u,hu⟩ := hg c.2
  obtain ⟨v,hv⟩ := hg p.1
  obtain ⟨w,hw⟩ := hg p.2
  change ∃ a : Expr, a.code =
    if c.1 = 0 then pair 0 c.2 else
    if c.1 = 1 then var.code else
    if c.1 = 2 then bin 2 (get p.1) (get p.2) else
    if c.1 = 3 then bin 3 (get p.1) (get p.2) else
    if c.1 = 4 then bin 4 (get p.1) (get p.2) else
    if c.1 = 5 then bin 5 (get p.1) (get p.2) else
    if c.1 = 6 then pair 6 (get c.2) else pair 7 (get c.2)
  rw [← hu,← hv,← hw]
  split_ifs
  · exact ⟨.nat _,rfl⟩
  · exact ⟨.var,rfl⟩
  · exact ⟨.add v w,rfl⟩
  · exact ⟨.sub v w,rfl⟩
  · exact ⟨.mul v w,rfl⟩
  · exact ⟨.div v w,rfl⟩
  · exact ⟨.sin u,rfl⟩
  · exact ⟨.exp u,rfl⟩

private theorem has_code (n : ℕ) : ∃ a : Expr, a.code = normalize n := by
  have h : ∀ k ∈ normOps.table n, ∃ a : Expr, a.code = k := by
    induction n with
    | zero => exact fun _ h => (List.not_mem_nil h).elim
    | succ n ih =>
      intro k hk
      change k ∈ normOps.table n ++ [normalize n] at hk
      rcases List.mem_append.mp hk with h|h
      · exact ih k h
      · rw [List.mem_singleton.mp h]
        exact good_entry n ih
  exact good_entry n h

noncomputable def decode (n : ℕ) : Expr := Classical.choose (has_code n)

theorem code_decode (n : ℕ) : (decode n).code = normalize n :=
  Classical.choose_spec (has_code n)

theorem decode_code (a : Expr) : decode a.code = a :=
  Expr.code_injective ((code_decode _).trans (normalize_code a))

end Scalar.Expr.Compiler
