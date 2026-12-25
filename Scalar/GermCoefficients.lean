import Scalar.GermGrouping

/-!
# Checking polynomial cancellation by four phase counts

For each argument group and each monomial that appears in the list, compare
the two pairs of counts of opposite powers of i. These integer comparisons
certify exactly that every coefficient polynomial is identically zero.
-/

namespace Scalar.Germ
open Complex MvPolynomial

def same (l m : List ℕ) : Bool :=
  (l ++ m).all fun i => ((l.filter (· == i)).length == (m.filter (· == i)).length)

private theorem powers_apply (l : List ℕ) (i : ℕ) :
    powers l i = (l.filter (· == i)).length := by
  induction l with
  | nil => simp [powers]
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp [powers,ih,add_comm]
    · simp [powers,ih,h]

private theorem powers_miss (l : List ℕ) (i : ℕ) (h : i ∉ l) : powers l i = 0 := by
  induction l with
  | nil => simp [powers]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp [powers,Ne.symm h.1,ih h.2]

theorem same_iff (l m : List ℕ) : same l m = true ↔ powers l = powers m := by
  simp only [same,List.all_eq_true,beq_iff_eq,← powers_apply]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ l ++ m
    · exact h i hi
    · simp only [List.mem_append,not_or] at hi
      rw [powers_miss _ _ hi.1,powers_miss _ _ hi.2]
  · intro h i _
    rw [h]

def count (eq : Atom → Atom → Bool) (s : Terms) (u : Atom) (m : List ℕ) (p : ℕ) : ℕ :=
  (s.filter fun v => eq u v && same v.2.1 m && (v.1 % 4 == p)).length

def balanced (eq : Atom → Atom → Bool) (s : Terms) (u : Atom) (m : List ℕ) : Bool :=
  (count eq s u m 0 == count eq s u m 2) && (count eq s u m 1 == count eq s u m 3)

def cancel (eq : Atom → Atom → Bool) (s : Terms) : Bool :=
  s.all (fun u => s.all (fun v => balanced eq s u v.2.1))

private theorem phase_mod (n : ℕ) : I ^ n = I ^ (n % 4) := by
  conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]

theorem coeff_formula (eq : Atom → Atom → Bool) (s : Terms) (u : Atom) (m : List ℕ) :
    ((block eq u s).coeff (powers m) : ℂ) =
      ((count eq s u m 0 : ℂ) - count eq s u m 2) +
      ((count eq s u m 1 : ℂ) - count eq s u m 3) * I := by
  induction s with
  | nil => simp [block,count]
  | cons v s ih =>
    rw [block,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,IntermediateField.coe_add,ih]
    by_cases hev : eq u v = true
    · rw [ite_eq_left hev,coeff_monomial]
      by_cases hd : powers v.2.1 = powers m
      · rw [ite_eq_left hd]
        have hp : ((unitI ^ v.1 : GaussQ) : ℂ) = I ^ (v.1 % 4) := by
          rw [IntermediateField.coe_pow]
          exact phase_mod v.1
        rw [hp]
        have hm : v.1 % 4 < 4 := Nat.mod_lt _ (by decide)
        have hi : I^3 = -I := by rw [pow_succ,I_sq]; ring
        interval_cases hv : v.1 % 4 <;> simp [count,hev,same_iff,hd,hv,I_sq,hi] <;> ring
      · simp [count,hev,same_iff,hd]
    · simp [count,hev]

private theorem balanced_iff (eq : Atom → Atom → Bool) (s : Terms) (u : Atom) (m : List ℕ) :
    balanced eq s u m = true ↔ (block eq u s).coeff (powers m) = 0 := by
  rw [← Subtype.coe_inj,coeff_formula]
  simp [balanced,Complex.ext_iff,sub_eq_zero]

private theorem coeff_absent (eq : Atom → Atom → Bool) (s : Terms) (u : Atom) (m : ℕ →₀ ℕ)
    (h : ∀ v ∈ s, powers v.2.1 ≠ m) : (block eq u s).coeff m = 0 := by
  induction s with
  | nil => simp [block]
  | cons v s ih =>
    have hn := h v (List.mem_cons_self ..)
    have ht := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [block,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ht,add_zero]
    split <;> simp [coeff_monomial,hn]

theorem cancel_iff (eq : Atom → Atom → Bool) (s : Terms) :
    cancel eq s = true ↔ ∀ u ∈ s, block eq u s = 0 := by
  simp only [cancel,List.all_eq_true,balanced_iff]
  constructor
  · intro h u hu
    ext1 m
    rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    by_cases hm : ∃ v ∈ s, powers v.2.1 = m
    · obtain ⟨v,hv,rfl⟩ := hm
      exact h u hu v hv
    · exact coeff_absent eq s u m fun v hv he => hm ⟨v,hv,he⟩
  · intro h u hu v _
    rw [h u hu,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]

end Scalar.Germ
