import Scalar.RosenlichtPolynomial

/-!
# Comparison at an irreducible factor

Clear denominators after extracting the powers of one prime. Reduction
modulo that prime compares the order of a derivative with the possible
simple pole of a logarithmic derivative.
-/

noncomputable section
namespace Scalar.Rosenlicht

open Differential Polynomial
open scoped Classical

variable {K : Type} [Field K] [CharZero K] [Differential K]
  {A : IntermediateField ℚ K} (ha : ∀ a ∈ A, a′ ∈ A) {g Y : K} (hg : g ∈ A)
  (hy : Transcendental A Y) (hd : Y′ = Y * g′)

omit [CharZero K] in
private theorem quotient (u v : K) (hv : v ≠ 0) :
    (u/v)′ * v = u′ - u * Differential.logDeriv v := by
  rw [Derivation.leibniz_div,Differential.logDeriv]
  simp only [smul_eq_mul]
  field_simp

omit [CharZero K] in
private theorem cleared {p P q r s : K} {n i j : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (he : (P/(p^n*q))′ = Differential.logDeriv ((p^i*r)/(p^j*s))) :
    p * ((P′*q-P*q′)*r*s - p^n*q^2*(r′*s-r*s′)) =
      p′ * (n*P*q*r*s + p^n*q^2*((i - (j:K))*r*s)) := by
  have h := quotient P (p^n*q) (by exact mul_ne_zero (pow_ne_zero _ hp) hq)
  rw [he,Differential.logDeriv_div _ _ (mul_ne_zero (pow_ne_zero _ hp) hr)
    (mul_ne_zero (pow_ne_zero _ hp) hs),
    Differential.logDeriv_mul _ _ (pow_ne_zero _ hp) hr,Differential.logDeriv_mul _ _ (pow_ne_zero _ hp) hs,
    Differential.logDeriv_mul _ _ (pow_ne_zero _ hp) hq,Differential.logDeriv_pow,Differential.logDeriv_pow,Differential.logDeriv_pow] at h
  simp only [Differential.logDeriv] at h
  field_simp at h
  linear_combination -h

include hy hd in
private theorem prime_dvd {p P q r s : A[X]} {n i j : ℕ}
    (hp : Prime p) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (he : (aeval Y P / aeval Y (p^n*q))′ =
      Differential.logDeriv (aeval Y (p^i*r) / aeval Y (p^j*s))) :
    p ∣ delta ha hg p *
        (C (n:A)*P*q*r*s + p^n*q^2*((C ((i:A)-j))*r*s)) := by
  refine ⟨(delta ha hg P*q-P*delta ha hg q)*r*s -
    p^n*q^2*(delta ha hg r*s-r*delta ha hg s),?_⟩
  apply (transcendental_iff_injective.mp hy)
  simp only [map_mul,map_pow] at he
  simp only [map_mul,map_add,map_sub,map_pow,map_natCast,eval_delta ha hg hd]
  exact (cleared (eval_ne hy hp.ne_zero) (eval_ne hy hq) (eval_ne hy hr) (eval_ne hy hs) he).symm

omit [Differential K] in
private theorem split_power {p Q : A[X]} (hp : Prime p) (hQ : Q ≠ 0) :
    ∃ (n : ℕ) (q : A[X]), Q = p ^ n * q ∧ ¬p ∣ q ∧ q ≠ 0 ∧ (p ∣ Q ↔ n ≠ 0) := by
  obtain ⟨q,h₁,h₂⟩ := (FiniteMultiplicity.of_prime_left hp hQ).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity p Q = n at h₁
  refine ⟨n,q,h₁,h₂,fun h => h₂ (by rw [h]; exact dvd_zero _),?_⟩
  rw [h₁]
  constructor
  · intro h he
    simp [he,h₂] at h
  · exact fun h => dvd_mul_of_dvd_left (dvd_pow_self _ h) _

omit [Differential K] in
private theorem no_constant {p : A[X]} (hp : Prime p) {a : A} (h : a ≠ 0) :
    ¬p ∣ C a := fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h)))

include hy hd in
theorem poles {P Q R S : A[X]} (hQ : Q ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0)
    (h₁ : IsUnit (gcd P Q)) (h₂ : IsUnit (gcd R S))
    (he : (aeval Y P / aeval Y Q)′ = Differential.logDeriv (aeval Y R / aeval Y S))
    {p : A[X]} (hp : Prime p) (h : p ∣ Q ∨ p ∣ R ∨ p ∣ S) :
    p ∣ delta ha hg p := by
  obtain ⟨n,q,hq,hq',hq₀,hn⟩ := split_power hp hQ
  obtain ⟨i,r,hr,hr',hr₀,hi⟩ := split_power hp hR
  obtain ⟨j,s,hs,hs',hs₀,hj⟩ := split_power hp hS
  rw [hq,hr,hs] at he
  apply (hp.dvd_mul.mp (prime_dvd ha hg hy hd hp hq₀ hr₀ hs₀ he)).resolve_right
  intro ht
  by_cases he' : n = 0
  · have hij : i ≠ j := by
      intro hh
      have ht' := h.resolve_left (mt hn.mp (not_not.mpr he'))
      have hi' : i ≠ 0 := ht'.elim hi.mp (fun h => hh.trans_ne (hj.mp h))
      have hj' : j ≠ 0 := hh.symm.trans_ne hi'
      exact hp.not_isUnit (isUnit_of_dvd_unit (dvd_gcd (hi.mpr hi') (hj.mpr hj')) h₂)
    have hnz : (i:A)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
    simp only [he',Nat.cast_zero,map_zero,zero_mul,zero_add,pow_zero,one_mul,sq,hp.dvd_mul,
      hq',hr',hs',no_constant hp hnz,or_self] at ht
  · have hu := (dvd_add_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self p he') _) _)).mp ht
    have hP : ¬p ∣ P := fun hP =>
      hp.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hP (hn.mpr he')) h₁)
    have hnz : (n:A) ≠ 0 := by exact_mod_cast he'
    simp only [hp.dvd_mul,hq',hr',hs',hP,no_constant hp hnz,or_self] at hu

omit [Differential K] in
theorem fraction (v : K) (hv : v ∈ IntermediateField.adjoin A ({Y} : Set K)) :
    ∃ P Q : A[X], Q ≠ 0 ∧ IsUnit (gcd P Q) ∧ v = aeval Y P / aeval Y Q := by
  by_cases hz : v = 0
  · exact ⟨0,1,one_ne_zero,by simp,by simp [hz]⟩
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff A v).mp hv
  obtain ⟨P,Q,hp,hq,hr⟩ := extract_gcd p q
  generalize gcd p q = d at hp hq
  rw [hp,hq,map_mul,map_mul] at he
  have hn : aeval Y d ≠ 0 := fun h => hz (by simp [he,h])
  exact ⟨P,Q,fun h => hz (by simp [he,h]),hr,by rw [he,mul_div_mul_left _ _ hn]⟩

end Scalar.Rosenlicht
