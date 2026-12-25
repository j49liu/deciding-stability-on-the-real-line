import Mathlib

/-!
# Differentiation in a simple exponential extension

The induced derivative preserves each monomial degree. In particular,
any polynomial dividing its derivative is multiplied by a scalar. Its
evaluation is then a scalar times a power of the exponential.
-/

noncomputable section

namespace Scalar.Rosenlicht

open Differential Polynomial

variable {K : Type} [Field K] [CharZero K] [Differential K]
  {A : IntermediateField ℚ K} (ha : ∀ a ∈ A, a′ ∈ A) {g Y : K} (hg : g ∈ A)
  (hy : Transcendental A Y) (hd : Y′ = Y * g′)

def part (n : ℕ) (a : A) : A :=
  ⟨(a : K)′ + n * (a : K) * g′,
    A.add_mem (ha _ a.2) (A.mul_mem (A.mul_mem (A.natCast_mem n) a.2) (ha _ hg))⟩

def delta (p : A[X]) : A[X] :=
  ∑ i ∈ p.support, monomial i (part ha hg i (p.coeff i))

theorem part_zero (n : ℕ) : part ha hg n 0 = 0 := by
  ext
  simp [part]

theorem coeff_delta (p : A[X]) (n : ℕ) : (delta ha hg p).coeff n = part ha hg n (p.coeff n) := by
  rw [delta,finsetSum_coeff,Finset.sum_eq_single n]
  · simp
  · intro i _ h
    simp [coeff_monomial,h]
  · intro h
    rw [mem_support_iff,not_ne_iff] at h
    simp [h,part_zero]

theorem natDegree_delta (p : A[X]) : (delta ha hg p).natDegree ≤ p.natDegree := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_delta,coeff_eq_zero_of_natDegree_lt hi,part_zero]

include hd in
theorem deriv_power (i : ℕ) : (Y ^ i)′ = i * Y^i * g′ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Derivation.leibniz,hd,ih]
    simp only [smul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

include hd in
theorem eval_delta (p : A[X]) : aeval Y (delta ha hg p) = (aeval Y p)′ := by
  conv_rhs => rw [p.as_sum_support]
  simp only [delta,map_sum,aeval_monomial,IntermediateField.algebraMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz,deriv_power hd]
  simp only [part,smul_eq_mul]
  ring

include hy in
omit [Differential K] in
theorem eval_ne {p : A[X]} (hp : p ≠ 0) : aeval Y p ≠ 0 :=
  fun h => hp ((transcendental_iff_injective.mp hy) (h.trans (map_zero _).symm))

include hy hd in
theorem delta_mul (p q : A[X]) : delta ha hg (p*q) = p*delta ha hg q + q*delta ha hg p := by
  apply (transcendental_iff_injective.mp hy)
  rw [eval_delta ha hg hd,map_mul,Derivation.leibniz,map_add,map_mul,map_mul,
    eval_delta ha hg hd,eval_delta ha hg hd]
  rfl

theorem scalar_of_dvd {p : A[X]} (hp : p ≠ 0) (h : p ∣ delta ha hg p) :
    ∃ c : A, delta ha hg p = C c * p := by
  obtain ⟨q,hq⟩ := h
  by_cases hz : q = 0
  · exact ⟨0,by simp [hq,hz]⟩
  have hn := natDegree_delta ha hg p
  rw [hq,natDegree_mul hp hz] at hn
  exact ⟨q.coeff 0,by rw [hq,mul_comm,← eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)]⟩

variable (hc : ∀ a : K, a′ = 0 → a ∈ A)

include hc hy hd in
theorem monomial_eval {p : A[X]} (hp : p ≠ 0) {c : A} (h : delta ha hg p = C c * p) :
    ∃ (b : K) (i : ℕ), b ∈ A ∧ b ≠ 0 ∧ aeval Y p = b * Y ^ i := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr hp
  have ha' : (p.coeff i : K) ≠ 0 := by
    exact_mod_cast mem_support_iff.mp hi
  have ho := congrArg (fun t : A[X] => (t.coeff i : K)) h
  simp only [coeff_delta,part,coeff_C_mul,IntermediateField.coe_mul] at ho
  have hd' : (aeval Y p)′ = (c : K) * aeval Y p := by
    rw [← eval_delta ha hg hd,h,map_mul,aeval_C,IntermediateField.algebraMap_apply]
  have ht : ((p.coeff i : K) * Y ^ i)′ = (c : K) * ((p.coeff i : K) * Y ^ i) := by
    rw [Derivation.leibniz,deriv_power hd]
    simp only [smul_eq_mul]
    linear_combination Y ^ i * ho
  have hn := pow_ne_zero i hy.ne_zero
  let d := aeval Y p / ((p.coeff i : K) * Y ^ i)
  have hd₀ : d′ = 0 := by
    rw [show d = _ from rfl,Derivation.leibniz_div,hd',ht]
    simp only [smul_eq_mul]
    ring
  refine ⟨d * (p.coeff i : K),i,A.mul_mem (hc d hd₀) (p.coeff i).2,
    mul_ne_zero (div_ne_zero (eval_ne hy hp) (mul_ne_zero ha' hn)) ha',?_⟩
  exact (by rw [mul_assoc]; exact (div_mul_cancel₀ _ (mul_ne_zero ha' hn)).symm)

include hc hy hd in
theorem descend {p q : A[X]} (hq : q ≠ 0) {c d : A}
    (h : delta ha hg q = C c * q)
    (ht : (aeval Y p / aeval Y q)′ = (d : K)) :
    aeval Y p / aeval Y q ∈ A := by
  have he : delta ha hg p = C c * p + C d * q := by
    apply (transcendental_iff_injective.mp hy)
    rw [map_add,map_mul,map_mul,aeval_C,aeval_C,eval_delta ha hg hd,
      IntermediateField.algebraMap_apply,IntermediateField.algebraMap_apply]
    have hn := eval_ne hy hq
    rw [Derivation.leibniz_div,← eval_delta ha hg hd q,h,map_mul,aeval_C] at ht
    simp only [smul_eq_mul,IntermediateField.algebraMap_apply] at ht
    field_simp at ht
    linear_combination ht
  obtain ⟨i,hi⟩ := support_nonempty.mpr hq
  have hb : (q.coeff i : K) ≠ 0 := by exact_mod_cast mem_support_iff.mp hi
  have he' := congrArg (fun t : A[X] => (t.coeff i : K)) he
  have h' := congrArg (fun t : A[X] => (t.coeff i : K)) h
  simp only [coeff_delta,part,coeff_add,coeff_C_mul,IntermediateField.coe_mul,
    IntermediateField.coe_add] at he' h'
  have hv : ((p.coeff i : K) / (q.coeff i : K))′ = (d : K) := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    linear_combination (q.coeff i : K) * he' - (p.coeff i : K) * h'
  have hr := hc (aeval Y p / aeval Y q - (p.coeff i : K) / (q.coeff i : K))
    (by rw [map_sub,ht,hv,sub_self])
  simpa using A.add_mem hr (A.div_mem (p.coeff i).2 (q.coeff i).2)

include hy hd in
theorem divides_of_primes {p : A[X]} (hp : p ≠ 0)
    (h : ∀ b, Prime b → b ∣ p → b ∣ delta ha hg b) : p ∣ delta ha hg p := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ a b h₁ h₂ ih =>
    rw [delta_mul ha hg hy hd]
    exact dvd_add
      (mul_dvd_mul_left _ (ih h₁ (fun t ht hta => h t ht (dvd_mul_of_dvd_right hta _))))
      (by rw [mul_comm a]; exact mul_dvd_mul_right (h b h₂ (dvd_mul_right _ _)) _)

end Scalar.Rosenlicht
