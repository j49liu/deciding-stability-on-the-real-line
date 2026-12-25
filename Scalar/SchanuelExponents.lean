import Scalar.SchanuelSupport

/-!
# Linear independence of exponentials of distinct closed arguments

The exponents can satisfy rational linear relations. Choosing an integer
basis for the full support and translating all exponent vectors makes
each exponential a different monomial, up to a common nonzero factor.
This permits coefficient comparison without computing a rational basis.
-/

noncomputable section

namespace Scalar
open Complex

namespace Support

variable {ι : Type} [Finite ι] {n : ℕ}

/-- A common translation makes all exponent coordinates nonnegative. -/
private theorem shifted {b : Fin n → ℂ} {z : ι → ℂ}
    (h : ∀ j, ∃ k : Fin n → ℤ, z j = ∑ i, (k i : ℂ) * b i) :
    ∃ (t : ℂ) (s : ι → (Fin n →₀ ℕ)), ∀ j, t + z j = ∑ i, (s j i : ℂ) * b i := by
  choose k hk using h
  obtain ⟨L,hL⟩ := (Set.finite_range (fun p : ι × Fin n => k p.1 p.2)).bddBelow
  let s (j : ι) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (k j i - L).toNat)
  refine ⟨∑ i, (-L : ℂ) * b i,s,?_⟩
  intro j
  rw [hk,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hlo : L ≤ k j i := hL ⟨(j,i),rfl⟩
  have hs : (s j i : ℤ) = k j i - L := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  rw [← Int.cast_natCast,hs,Int.cast_sub]
  ring

private theorem exp_indep {b : Fin n → ℂ} (hb : AlgebraicIndependent GaussQ (exp ∘ b))
    {z : ι → ℂ} (hz : Function.Injective z)
    (h : ∀ j, ∃ k : Fin n → ℤ, z j = ∑ i, (k i : ℂ) * b i) :
    LinearIndependent GaussQ (exp ∘ z) := by
  obtain ⟨t,s,hs⟩ := shifted h
  have hinj : Function.Injective s := by
    intro j k he
    apply hz
    exact add_left_cancel (a := t) (by rw [hs j,hs k,he])
  let φ := MvPolynomial.aeval (R := GaussQ) (exp ∘ b)
  have hφ : Function.Injective φ := hb
  have hi := ((MvPolynomial.basisMonomials (Fin n) GaussQ).linearIndependent.comp s hinj).map'
    φ.toLinearMap (LinearMap.ker_eq_bot.mpr hφ)
  apply LinearIndependent.of_comp (LinearMap.mulLeft GaussQ (exp t))
  convert hi using 1
  funext j
  simp only [Function.comp_apply, LinearMap.mulLeft_apply, ← Complex.exp_add, hs j, exp_sum,
    exp_nat_mul, MvPolynomial.coe_basisMonomials, φ, AlgHom.toLinearMap_apply,
    MvPolynomial.aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

end Support

/-- Distinct closed arguments give linearly independent exponentials
over the Gaussian rationals, even when the arguments themselves are
rationally dependent. -/
theorem Schanuel.exp_independent (sc : Schanuel) {ι : Type} [Finite ι]
    {z : ι → ℂ} (hz : Function.Injective z) (hg : ∀ i, Generated (z i)) :
    LinearIndependent GaussQ (exp ∘ z) := by
  obtain ⟨s,hs,hc,hm⟩ := Generated.common hg
  obtain ⟨n,b,hl,hb,h⟩ := Support.lattice_basis hs
  have : Algebra.IsAlgebraic ℚ GaussQ := gaussQ_algebraic
  have hi := sc.independent GaussQ b hl (hc.basis_mem hb h)
  exact Support.exp_indep hi hz (fun i => h (z i) (hm i))

end Scalar
