import Scalar.RosenlichtPoles

/-!
# Rosenlicht descent for a single exponential generator

In characteristic zero, each prime occurring in the reduced denominator
of V or either part of H must divide its derivative. The induced polynomial
derivative preserves degrees. An eigenvector comparison gives the monomial
form of H and a coefficient comparison descends V to the base field.
-/

namespace Scalar

open Differential Polynomial Rosenlicht
open scoped Classical

theorem rosenlicht {K : Type} [Field K] [CharZero K] [Differential K]
    (A : IntermediateField ℚ K) (ha : ∀ a ∈ A, a′ ∈ A)
    (hc : ∀ a : K, a′ = 0 → a ∈ A)
    {g Y V H : K} (hg : g ∈ A) (hy : Transcendental A Y)
    (hd : Y′ = Y * g′)
    (hv : V ∈ IntermediateField.adjoin A ({Y} : Set K))
    (hh : H ∈ IntermediateField.adjoin A ({Y} : Set K))
    (hn : H ≠ 0) (he : V′ = Differential.logDeriv H) :
    V ∈ A ∧ ∃ (b : K) (m : ℤ), b ∈ A ∧ b ≠ 0 ∧ H = b * Y ^ m := by
  obtain ⟨P,Q,hQ,h₁,hV⟩ := fraction _ hv
  obtain ⟨R,S,hS,h₂,hH⟩ := fraction _ hh
  have hR : R ≠ 0 := fun h => hn (by simp [hH,h])
  rw [hV,hH] at he ⊢
  have h := fun {p : A[X]} (hp : Prime p) => poles ha hg hy hd hQ hR hS h₁ h₂ he hp
  obtain ⟨c,hc'⟩ := scalar_of_dvd ha hg hQ (divides_of_primes ha hg hy hd hQ
    (fun _ hp hd => h hp (Or.inl hd)))
  obtain ⟨r,hr⟩ := scalar_of_dvd ha hg hR (divides_of_primes ha hg hy hd hR
    (fun _ hp hd => h hp (Or.inr (Or.inl hd))))
  obtain ⟨s,hs⟩ := scalar_of_dvd ha hg hS (divides_of_primes ha hg hy hd hS
    (fun _ hp hd => h hp (Or.inr (Or.inr hd))))
  constructor
  · have aux {p : A[X]} (hp : p ≠ 0) {d : A} (h : delta ha hg p = C d * p) :
        Differential.logDeriv (aeval Y p) = (d:K) := by
      rw [Differential.logDeriv,← eval_delta ha hg hd,h,map_mul,
        aeval_C,IntermediateField.algebraMap_apply,mul_div_cancel_right₀ _ (eval_ne hy hp)]
    rw [Differential.logDeriv_div _ _ (eval_ne hy hR) (eval_ne hy hS),aux hR hr,aux hS hs] at he
    exact descend ha hg hy hd hc hQ (d := r-s) hc' he
  · obtain ⟨a,i,ha',ha₀,h₃⟩ := monomial_eval ha hg hy hd hc hR hr
    obtain ⟨b,j,hb',hb₀,h₄⟩ := monomial_eval ha hg hy hd hc hS hs
    refine ⟨a/b,(i:ℤ)-j,A.div_mem ha' hb',div_ne_zero ha₀ hb₀,?_⟩
    rw [h₃,h₄,zpow_sub₀ hy.ne_zero,zpow_natCast,zpow_natCast,div_mul_div_comm]

end Scalar
