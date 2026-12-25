import Scalar.PeriodicLine

/-! A nonzero periodic eigenfunction of a nonresonant real flow is constant. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Set Filter Topology Real

variable {d n : ℕ} {a : Ang d → ℝ} {c : Ang d}
  {e : Ang n →L[ℝ] Ang d} {v : Ang n}

theorem Coefficient.rigid (ha : Coefficient c a) (he : BlockMap e) (hv : Nonresonant v)
    (hn : a c ≠ 0) {k : ℝ}
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => a (c+s • e v)) (k * a (c+t • e v)) t) :
    k = 0 ∧ ∀ᶠ z in 𝓝 (0 : Ang n), a (c + e z) = a c := by
  obtain ⟨f,hp,hf,ha⟩ := ha
  have hne : 2 * π ≠ 0 := by positivity
  let θ := fun z => c + (2*π) • e z
  have hθ : Continuous θ := by unfold θ; fun_prop
  have h0 : θ 0 = c := by simp [θ]
  have ht : Tendsto θ (𝓝 0) (𝓝 c) := h0 ▸ hθ.tendsto 0
  have hr := ht.eventually (ha.and ((continuous_aenv.tendsto c).eventually
    (MExpr.regular_near hf)))
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp hr
  let b := fun z => a (θ z)
  have hb : ContinuousOn b s := by
    refine ContinuousOn.congr (f := fun z => f.eval (aenv (θ z))) ?_ (fun z h => (hs h).1)
    intro z h
    exact ((MExpr.continuousAt (hs h).2).comp (f := aenv ∘ θ) ((continuous_aenv.comp hθ).continuousAt)).continuousWithinAt
  have h0' : b 0 = a c := by simp [b,h0]
  have hl := local_exp hd
  have heq (y : Ang n) (hy : y ∈ s) (t : ℝ) (h : project y = project 0 + line v t) :
      b y = b 0 * Real.exp (k * (2*π) * t) := by
    have hyy : project y = project (t • v) := by simpa using h.trans (project_shift 0 v t).symm
    have hper := he.periodic c hyy hp
    have hθ' : θ (t • v) = c + ((2*π)*t) • e v := by simp [θ,smul_smul]
    have hl' : ∀ᶠ u : ℝ in 𝓝 0, (a (c+u • e v) : ℂ) =
        (a c : ℂ) * Complex.exp ((k:ℂ) * u) := by
      filter_upwards [hl] with u h
      simpa using congrArg Complex.ofReal h
    have ht' : f.Defined (aenv (θ (t • v))) := hper.1.mp (hs hy).2
    rw [hθ'] at ht'
    have hval := line_transfer ha hf (e v) (g := fun z => (a c : ℂ) *
      Complex.exp ((k:ℂ)*z)) (fun z => analyticAt_const.mul
        (analyticAt_const.mul analyticAt_id).cexp) hl' _ ht'
    change a (θ y) = _
    rw [(hs hy).1,h0',show f.eval (aenv (θ y)) = f.eval (aenv (θ (t • v))) from hper.2,hθ']
    apply Complex.ofReal_injective
    simpa [mul_assoc] using hval
  obtain ⟨hk,hb'⟩ := transport_rigid open_project hv ho hb hz (h0' ▸ hn) (k*(2*π)) heq
  refine ⟨(mul_eq_zero.mp hk).resolve_right hne,?_⟩
  have hg : Tendsto (fun z : Ang n => (2*π)⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using! (show Tendsto (fun z : Ang n => (2*π)⁻¹ • z) (𝓝 0) (𝓝 ((2*π)⁻¹ • (0 : Ang n))) from (tendsto_id.const_smul ((2*π)⁻¹)))
  filter_upwards [hg.eventually (ho.mem_nhds hz)] with z h
  simpa only [b,θ,map_smul,smul_inv_smul₀ hne,map_zero,smul_zero,add_zero] using hb' _ h

theorem Coefficient.flat_slope (ha : Coefficient c a) {v : Ang d}
    (hv : ∀ i, v i = 0 ∨ v i = 1) {k : ℝ}
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => a (c+s • v)) k t) : k = 0 := by
  obtain ⟨f,hp,hf,ha⟩ := ha
  have hper := hp c (c+(2*π) • v) (by
    intro i
    rcases hv i with h|h <;> simp [h, Real.sin_add_two_pi, Real.cos_add_two_pi])
  have hl : ∀ᶠ u : ℝ in 𝓝 0, (a (c+u • v) : ℂ) = (a c : ℂ) + (k:ℂ)*u := by
    filter_upwards [local_affine hd] with u h
    simpa using congrArg Complex.ofReal h
  have hval := line_transfer ha hf v (g := fun z => (a c : ℂ) + (k:ℂ)*z)
    (fun z => analyticAt_const.add (analyticAt_const.mul analyticAt_id)) hl _ (hper.1.mp hf)
  rw [← hper.2, ← ha.self_of_nhds] at hval
  have hh : a c = a c + k*(2*π) := Complex.ofReal_injective (by simpa using hval)
  exact (mul_eq_zero.mp (by linarith : k*(2*π) = 0)).resolve_right (by positivity)

end Scalar.Tail.Asymptotic
