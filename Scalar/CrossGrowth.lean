import Scalar.FiveFlat

/-! Recover a polynomial bound at infinity for each derivative before
inversion, using the same majorants as in the flatness proof. -/
namespace Scalar
open Filter Topology Polynomial

private theorem inverted_jet {H : ℝ → ℝ} (h : FiveAmp (fun x => H x⁻¹)) (n : ℕ) :
    ∃ f, FiveAmp f ∧ ∀ t : ℝ, t ≠ 0 → iteratedDeriv n H t = f t⁻¹ := by
  induction n with
  | zero => exact ⟨_,h,fun t _ => by simp⟩
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hd⟩ := hf.derivative
    refine ⟨_,hg.mul ((FiveAmp.id.pow 2).neg),fun t ht => ?_⟩
    have hd' := (hd t⁻¹ (inv_ne_zero ht)).comp t (hasDerivAt_inv ht)
    have h' := hd'.congr_of_eventuallyEq (f₁ := iteratedDeriv n H)
      ((eventually_ne_nhds ht).mono fun y hy => he y hy)
    rw [iteratedDeriv_succ,h'.deriv]
    simp [inv_pow]

theorem FiveData.derivative_bound {H : ℕ → ℝ → ℝ} (h : FiveData H) (e n : ℕ) :
    ∃ p : ℝ[X], ∀ t : ℝ, 1 ≤ |t| → |iteratedDeriv n (H e) t| ≤ p.eval (t^4) := by
  obtain ⟨f,hf,he⟩ := inverted_jet (h.amp e) n
  obtain ⟨p,hp⟩ := hf.majorant
  refine ⟨p,fun t ht => ?_⟩
  have hn : t ≠ 0 := abs_pos.mp (by linarith)
  rw [he t hn]
  have hb := hp t⁻¹ (by rw [abs_inv]; exact inv_le_one_of_one_le₀ ht)
  simpa [inv_pow] using hb

end Scalar
