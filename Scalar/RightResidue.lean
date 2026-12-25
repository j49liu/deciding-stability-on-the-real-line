import Scalar.RightMeromorphic

/-!
# A logarithmic derivative has at most a simple pole

If the valuation of a meromorphic germ is nonzero, multiplication
by the variable turns its logarithmic derivative into a unit. This
gives the last step of the descent without differentiating Laurent series.
-/

noncomputable section
namespace Scalar.Right
open Differential

variable {a b : K}

theorem residue_unit {u : ℂ} (h : At a u) (hu : u ≠ 0) : At (X * Differential.logDeriv a) 0 := by
  obtain ⟨v,hv⟩ := Reg.deriv (a := a) ⟨u,h⟩
  simpa [Differential.logDeriv] using X_at.mul (hv.div h hu)

theorem residue_factor {u : ℂ} (h : At a u) (hu : u ≠ 0) (n : ℕ) :
    At (X * Differential.logDeriv (X ^ n * a)) n := by
  rw [Differential.logDeriv_mul _ _ (pow_ne_zero _ X_ne) (h.ne hu),mul_add,Differential.logDeriv_pow]
  have hx : X * ((n : K) * Differential.logDeriv X) = n := by
    rw [Differential.logDeriv,X_diff]
    have := X_ne
    field_simp
  rw [hx]
  simpa using (At.nat n).add (residue_unit h hu)

theorem residue (ha : a ∈ M) (hne : a ≠ 0) :
    ∃ v, At (X * Differential.logDeriv a) v ∧ (v = 0 → Reg a) := by
  obtain ⟨a,b,h1,h2,hb,rfl⟩ := ha
  have ha' : a ≠ 0 := fun he => hne (by rw [he,zero_div])
  obtain ⟨n,f,u,hf,hu,rfl⟩ := factor h1 ha'
  obtain ⟨m,g,v,hg,hv,rfl⟩ := factor h2 hb
  refine ⟨(n:ℂ) - m,?_,?_⟩
  · rw [Differential.logDeriv_div _ _ ha' hb,mul_sub]
    exact (residue_factor hf hu n).sub (residue_factor hg hv m)
  · intro h
    have he : n = m := by exact_mod_cast sub_eq_zero.mp h
    rw [he,mul_div_mul_left _ _ (pow_ne_zero m X_ne)]
    exact ⟨_,hf.div hg hv⟩

theorem base_descent (ha : a ∈ M) (hb : b ∈ M) (hne : b ≠ 0)
    (he : a′ = Differential.logDeriv b) : Reg a := by
  by_cases hn : a = 0
  · exact hn ▸ reg_zero
  obtain ⟨u,hu,hreg⟩ := residue ha hn
  by_cases h : u = 0
  · exact hreg h
  obtain ⟨v,hv,_⟩ := residue hb hne
  have hdiv := hv.div hu h
  rw [← he, show X * a′ = a * (X * Differential.logDeriv a) by
    rw [Differential.logDeriv]; field_simp, mul_div_cancel_right₀ _ (hu.ne h)] at hdiv
  exact ⟨_,hdiv⟩

end Scalar.Right
