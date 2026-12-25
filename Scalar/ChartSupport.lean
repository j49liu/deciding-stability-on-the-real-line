import Mathlib

/-!
# Finite cancellation in several small variables

Dickson's lemma makes the set of minimal support indices finite. To split
a chart, take a minimal index β, extract the entire orthant above β, and
subtract its contribution before treating the next index. This avoids
any choice of a truncation bound. Each step uses shifts by a multi-index,
multiplication by a monomial, and subtraction. Every remaining minimal
coefficient survives unchanged since the minimal indices are incomparable.
-/

namespace Scalar.Tail.Chart

abbrev Index (ι : Type) := ι → ℕ

section Support
variable {ι R : Type} [Fintype ι] [Zero R]

def IsMin (a : Index ι → R) (β : Index ι) : Prop :=
  Minimal (fun n => a n ≠ 0) β

omit [Fintype ι] in
theorem isMin_antichain (a : Index ι → R) : IsAntichain (· ≤ ·) {β | IsMin a β} := by
  intro β hβ γ hγ hne hle
  exact hne (le_antisymm hle (hγ.2 hβ.1 hle))

theorem isMin_finite (a : Index ι → R) : {β | IsMin a β}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (isMin_antichain a)

/-- The minimal indices, including the zero index when the constant term is nonzero. -/
noncomputable def minima (a : Index ι → R) : Finset (Index ι) :=
  (isMin_finite a).toFinset

@[simp] theorem mem_minima {a : Index ι → R} {β : Index ι} :
    β ∈ minima a ↔ IsMin a β := Set.Finite.mem_toFinset _

theorem covered (a : Index ι → R) (n : Index ι) (h : a n ≠ 0) :
    ∃ β ∈ minima a, β ≤ n := by
  induction n using WellFounded.induction (wellFounded_lt (α := Index ι)) with
  | h n ih =>
    by_cases hm : IsMin a n
    · exact ⟨n,mem_minima.mpr hm,le_rfl⟩
    · rw [IsMin,minimal_iff_forall_lt] at hm
      push Not at hm
      obtain ⟨k,hk,hkn⟩ := hm h
      obtain ⟨β,hβ,hb⟩ := ih k hk hkn
      exact ⟨β,hβ,hb.trans hk.le⟩

theorem minima_nonempty {a : Index ι → R} : (minima a).Nonempty ↔ a ≠ 0 := by
  constructor
  · rintro ⟨β,hβ⟩ he
    exact (mem_minima.mp hβ).1 (congrFun he β)
  · intro he
    obtain ⟨n,hn⟩ := Function.ne_iff.mp he
    obtain ⟨β,hβ,_⟩ := covered a n hn
    exact ⟨β,hβ⟩

end Support

/-- Operations used by the finite splitting algorithm. A shift by β
means applying the removable tail divisions βᵢ times in coordinate i.
Placing a chart at β means multiplying it by the monomial with index β. -/
structure Ops (ι C : Type) where
  shift : Index ι → C → C
  place : Index ι → C → C
  sub : C → C → C

namespace Ops

variable {ι C R : Type} [Fintype ι] [AddCommGroup R] (o : Ops ι C)

def rest (β : Index ι) (c : C) : C := o.sub c (o.place β (o.shift β c))

/-- The chart assigned to β. Only its values on indices in the list are used. -/
def part : List (Index ι) → C → Index ι → C
  | [], c, _ => c
  | i :: l, c, β => if i = β then o.shift β c else part l (o.rest i c) β

/-- Taylor coefficient rules for the three operations. -/
structure Correct (coeff : C → Index ι → R) : Prop where
  shift : ∀ β c n, coeff (o.shift β c) n = coeff c (β + n)
  place : ∀ β c n, coeff (o.place β c) n = if β ≤ n then coeff c (n - β) else 0
  sub : ∀ c d n, coeff (o.sub c d) n = coeff c n - coeff d n

variable {o} {coeff : C → Index ι → R} (h : o.Correct coeff)

namespace Correct

include h

theorem rest_coeff (β : Index ι) (c : C) (n : Index ι) :
    coeff (o.rest β c) n = if β ≤ n then 0 else coeff c n := by
  rw [Ops.rest,h.sub,h.place,h.shift]
  split
  · rename_i hn
    rw [add_tsub_cancel_of_le hn, sub_self]
  · rw [sub_zero]

theorem part_coeff (l : List (Index ι)) (c : C) (β : Index ι) (hβ : β ∈ l) (n : Index ι) :
    coeff (o.part l c β) n = 0 ∨ coeff (o.part l c β) n = coeff c (β + n) := by
  induction l generalizing c with
  | nil => simp at hβ
  | cons i l ih =>
    rw [Ops.part]
    split
    · exact Or.inr (h.shift _ _ _)
    · rename_i hi
      have hb := ih (o.rest i c) ((List.mem_cons.mp hβ).resolve_left (Ne.symm hi))
      rw [h.rest_coeff] at hb
      split at hb <;> tauto

/-- A minimal index has not already been assigned to an earlier orthant. -/
theorem part_constant (l : List (Index ι)) (c : C) (β : Index ι) (hβ : β ∈ l)
    (hanti : ∀ i ∈ l, i ≠ β → ¬i ≤ β) :
    coeff (o.part l c β) 0 = coeff c β := by
  induction l generalizing c with
  | nil => simp at hβ
  | cons i l ih =>
    rw [Ops.part]
    split
    · rw [h.shift, add_zero]
    · rename_i hi
      rw [ih _ ((List.mem_cons.mp hβ).resolve_left (Ne.symm hi))
        (fun j hj => hanti j (List.mem_cons_of_mem _ hj)), h.rest_coeff,
        ite_eq_right (hanti i (List.mem_cons_self ..) hi)]

/-- A finite list covering the support suffices for an exact reconstruction. -/
theorem split (l : List (Index ι)) (hl : l.Nodup) (c : C)
    (hc : ∀ n, coeff c n ≠ 0 → ∃ β ∈ l, β ≤ n) (n : Index ι) :
    coeff c n = ∑ β ∈ l.toFinset, coeff (o.place β (o.part l c β)) n := by
  induction l generalizing c with
  | nil =>
    have hz : coeff c n = 0 := by
      by_contra hn
      obtain ⟨_,hβ,_⟩ := hc n hn
      simp at hβ
    simp [hz]
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have hr : ∀ m, coeff (o.rest i c) m ≠ 0 → ∃ β ∈ l, β ≤ m := by
      intro m hm
      rw [h.rest_coeff] at hm
      split at hm
      · contradiction
      · rename_i hne
        obtain ⟨β,hβ,hb⟩ := hc m hm
        rcases List.mem_cons.mp hβ with rfl|hβ'
        · contradiction
        · exact ⟨β,hβ',hb⟩
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
    have he : o.part (i :: l) c i = o.shift i c := by simp [Ops.part]
    rw [he]
    have hs := ih hl' (o.rest i c) hr
    rw [Ops.rest,h.sub] at hs
    rw [← sub_eq_iff_eq_add', hs]
    apply Finset.sum_congr rfl
    intro β hβ
    have hne : i ≠ β := fun eq => hi (eq.symm ▸ List.mem_toFinset.mp hβ)
    simp only [Ops.part,ite_eq_right hne,Ops.rest]

/-- Exact finite decomposition into the minimal monomials, with
the correct constant term of every remaining factor. -/
theorem split_minima (c : C) :
    ∃ d : Index ι → C, d = o.part (minima (coeff c)).toList c ∧
      (∀ n, coeff c n = ∑ β ∈ minima (coeff c), coeff (o.place β (d β)) n) ∧
      (∀ β ∈ minima (coeff c), coeff (d β) 0 = coeff c β) ∧
      (∀ β ∈ minima (coeff c), ∀ n, coeff (d β) n = 0 ∨ coeff (d β) n = coeff c (β + n)) := by
  let s := minima (coeff c)
  refine ⟨o.part s.toList c,rfl,?_,?_,?_⟩
  · have hs : ∀ n, coeff c n ≠ 0 → ∃ β ∈ s.toList, β ≤ n := by
      simpa only [Finset.mem_toList] using covered (coeff c)
    intro n
    simpa only [Finset.toList_toFinset] using h.split s.toList s.nodup_toList c hs n
  · intro β hb
    apply h.part_constant _ _ _ (Finset.mem_toList.mpr hb)
    intro i hi
    exact isMin_antichain (coeff c) (mem_minima.mp (Finset.mem_toList.mp hi))
      (mem_minima.mp hb)
  · exact fun β hb => h.part_coeff _ _ _ (Finset.mem_toList.mpr hb)

end Correct
end Ops

end Scalar.Tail.Chart
