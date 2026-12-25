import Mathlib

/-! An algebraic exponential supplies a logarithmic derivative in the base field. -/
noncomputable section
namespace Scalar.Descent
open Differential

variable {K : Type} [Field K] [CharZero K] [Differential K]

theorem alg_log (E : IntermediateField ℚ K) (hd : ∀ z ∈ E, z′ ∈ E)
    {y v : K} (hy : y ≠ 0) (hv : v ∈ E) (he : y′ = y * v) (halg : IsAlgebraic E y) :
    ∃ (n : ℕ) (b : K), 0 < n ∧ b ∈ E ∧ b ≠ 0 ∧ Differential.logDeriv b = n * v := by
  let p := minpoly E y
  let n := p.natDegree
  have hp := halg.isIntegral
  have hn : 0 < n := minpoly.natDegree_pos hp
  let a : ℕ → K := fun i => (p.coeff i).val
  have ha (i : ℕ) : a i ∈ E := (p.coeff i).property
  have ha0 : a 0 ≠ 0 := fun h => minpoly.coeff_zero_ne_zero hp hy (Subtype.ext h)
  have h0 : (∑ i : Fin n, a i * y ^ (i:ℕ)) + y ^ n = 0 := by
    have h := minpoly.aeval E y
    rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,
      (minpoly.monic hp).coeff_natDegree,one_smul, Finset.sum_range] at h
    simp only [Algebra.smul_def] at h
    exact h
  have hpow (k : ℕ) : (y ^ k)′ = (k:K) * v * y^k := by
    have h := Differential.logDeriv_pow k y
    rw [Differential.logDeriv,Differential.logDeriv,he,mul_div_cancel_left₀ _ hy] at h
    exact (div_eq_iff (pow_ne_zero k hy)).mp h
  let c (i : ℕ) := (a i)′ + ((i:K) - n) * v * a i
  have hc (i : ℕ) : c i ∈ E := E.add_mem (hd _ (ha i))
    (E.mul_mem (E.mul_mem (E.sub_mem (E.natCast_mem i) (E.natCast_mem n)) hv) (ha i))
  have h1 : ∑ i : Fin n, c i * y ^ (i:ℕ) = 0 := by
    have h := congrArg (fun z : K => z′) h0
    simp only [map_add,map_zero,map_sum] at h
    have heq (i : ℕ) : c i * y ^ i = (a i * y ^ i)′ - (n:K) * v * (a i * y^i) := by
      rw [Derivation.leibniz,hpow,smul_eq_mul,smul_eq_mul]
      unfold c
      ring
    simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hpow] at h
    linear_combination h - (n:K) * v * h0
  let w : Fin n → E := fun i => ⟨c i,hc i⟩
  have hc0 : c 0 = 0 := by
    have h := Fintype.linearIndependent_iff.mp (linearIndependent_pow (K := E) y) w
    have h' := h (by simp only [Algebra.smul_def]; exact h1) ⟨0,hn⟩
    exact congrArg Subtype.val h'
  refine ⟨n,a 0,hn,ha _,ha0,(div_eq_iff ha0).mpr ?_⟩
  simp only [c,Nat.cast_zero,zero_sub] at hc0
  linear_combination hc0

end Scalar.Descent
