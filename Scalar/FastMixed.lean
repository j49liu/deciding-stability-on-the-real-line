import Scalar.FastLog

/-! A normalized vector field commutes with differentiation in a fast angle. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Topology

variable {d n : ℕ} {c : Ang d} {h : ℕ} {F : Term d}
  {D : Point d → Point d} {e : Ang n →L[ℝ] Ang d} {v : Ang n}

theorem Fast.mixed (hd : Fast c D e v) (hf : Tame c h F) (i : Fin d)
    (hi : ∃ z, e z = axis i) :
    along D (along (turn (axis i)) F) =ᶠ[tube c] along (turn (axis i)) (along D F) := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨k,hk⟩ := hd.total hf
  filter_upwards [hf.smooth,(hf.angleD i).path D,hk.path (turn (axis i))] with p hp h1 h2
  have hc := ((hp.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 (x y : Point d) :
      HasDerivAt (fun s : ℝ => fderiv ℝ F (p + s • x) y)
        (fderiv ℝ (fderiv ℝ F) p x y) 0 := by
    have hn : HasDerivAt (fun s : ℝ => fderiv ℝ F (p + s • x))
        (fderiv ℝ (fderiv ℝ F) p x) 0 := hc.hasLineDerivAt x
    simpa using hn.clm_apply (hasDerivAt_const (0:ℝ) y)
  refine (HasDerivAt.unique h1 (h3 (D p) (0,axis i))).trans
    ((hp.isSymmSndFDerivAt (by simp)) _ _ |>.trans ?_)
  symm
  apply HasDerivAt.unique h2
  apply (h3 (0,axis i) (D p)).congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  have hh : D (p + s • turn (axis i) p) = D p := by
    rw [show p + s • turn (axis i) p = (p.1,p.2 + e (s • z)) by ext <;> simp [turn,hz]]
    exact hd.independent _ _
  simp only [along,hh]; rfl

theorem Fast.bounded_mixed (hd : Fast c D e v) (hc : Trichotomy c) (hf : Tame c h F)
    (hb : Bounded c (along D F)) (i : Fin d) (hi : ∃ z, e z = axis i) :
    Bounded c (along D (along (turn (axis i)) F)) := by
  obtain ⟨k,hk⟩ := hd.total hf
  obtain ⟨a,_,ha,hl⟩ := hc.bounded hk hb
  exact Bounded.of_tendsto ((hl.angleD hc hk ha i).center.congr' (hd.mixed hf i hi).symm)

end Scalar.Tail.Asymptotic
