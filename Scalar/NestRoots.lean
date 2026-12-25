import Mathlib

/-!
# Two simple crossings of a level

For a function `H = u² + R`, compare the increment of `R` with that of
`u` near each root and between roots. The first comparison bounds the
slope away from zero. The second makes each sign of `u` possible at
most once among the roots.
-/

namespace Scalar.Nest

open Filter Set Topology

variable {H u : ℝ → ℝ}

private theorem separation {v w : ℝ}
    (hs : |v-w| ≤ |u v-u w| ∧
      |(H v-u v^2)-(H w-u w^2)| ≤ (1/4)*|u v-u w|)
    (hu : 1/2 ≤ |u v+u w|) :
    |v-w| ≤ 4 * |H v-H w| := by
  have h₁ : |u v-u w| * (1/2) ≤ |H v-H w| + 1/4 * |u v-u w| := by
    calc
      _ ≤ |u v-u w| * |u v+u w| := by gcongr
      _ = |(H v-H w) - ((H v-u v^2)-(H w-u w^2))| := by
        rw [← abs_mul]
        ring_nf
      _ ≤ |H v-H w| + |(H v-u v^2)-(H w-u w^2)| := abs_sub _ _
      _ ≤ _ := add_le_add le_rfl hs.2
  linarith [hs.1]

private theorem simple {v : ℝ} (hd : DifferentiableAt ℝ H v)
    (hc : Continuous u) (hu : 1/2 ≤ |u v|)
    (hs : ∀ᶠ w in 𝓝 v, |v-w| ≤ |u v-u w| ∧
      |(H v-u v^2)-(H w-u w^2)| ≤ (1/4)*|u v-u w|) :
    deriv H v ≠ 0 := by
  have h₀ : 1/2 < |u v+u v| := by
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₁ : ∀ᶠ w in 𝓝 v, 1/2 < |u v+u w| :=
    continuousAt_const.eventually_lt (continuousAt_const.add hc.continuousAt).abs h₀
  have h₂ : ∀ᶠ w in 𝓝[≠] v, 1/4 ≤ |slope H v w| := by
    filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds,
      h₁.filter_mono nhdsWithin_le_nhds] with w hw h h'
    have hwv := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw)
    rw [slope_def_field, abs_div, le_div_iff₀ (abs_pos.mpr hwv),
      abs_sub_comm w v, abs_sub_comm (H w) (H v)]
    linarith [separation h h'.le]
  have h₃ := ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).abs h₂
  intro hzero
  rw [hzero, abs_zero] at h₃
  norm_num at h₃

/-- A uniform bound on the number of roots, together with transversality. -/
theorem roots (hd : Differentiable ℝ H) (hc : Continuous u)
    (hu : ∀ v, H v = 1 → 1/2 ≤ |u v|)
    (hs : ∀ v, H v = 1 → ∀ᶠ w in 𝓝 v, |v-w| ≤ |u v-u w| ∧
      |(H v-u v^2)-(H w-u w^2)| ≤ (1/4)*|u v-u w|)
    (hp : ∀ v w, H v = 1 → H w = 1 → |v-w| ≤ |u v-u w| ∧
      |(H v-u v^2)-(H w-u w^2)| ≤ (1/4)*|u v-u w|) :
    (∀ v, H v = 1 → deriv H v ≠ 0) ∧
    ∃ s : Finset ℝ, s.card ≤ 2 ∧ ∀ t, H t = 1 → t ∈ s := by
  refine ⟨fun v hv => simple (hd v) hc (hu v hv) (hs v hv), ?_⟩
  have unique (v w : ℝ) (hv : H v = 1) (hw : H w = 1)
      (hsign : 1/2 ≤ |u v+u w|) : v = w := by
    have h := separation (hp v w hv hw) hsign
    simpa [hv, hw, sub_eq_zero] using h
  have hpos : ∃ a : ℝ, ∀ v, H v = 1 → 1/2 ≤ u v → v = a := by
    by_cases h : ∃ a, H a = 1 ∧ 1/2 ≤ u a
    · obtain ⟨a, ha, ha'⟩ := h
      refine ⟨a, fun v hv hv' => unique v a hv ha ?_⟩
      linarith [le_abs_self (u v + u a)]
    · exact ⟨0, fun v hv hv' => (h ⟨v, hv, hv'⟩).elim⟩
  have hneg : ∃ b : ℝ, ∀ v, H v = 1 → u v ≤ -(1/2) → v = b := by
    by_cases h : ∃ b, H b = 1 ∧ u b ≤ -(1/2)
    · obtain ⟨b, hb, hb'⟩ := h
      refine ⟨b, fun v hv hv' => unique v b hv hb ?_⟩
      linarith [neg_le_abs (u v + u b)]
    · exact ⟨0, fun v hv hv' => (h ⟨v, hv, hv'⟩).elim⟩
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  refine ⟨{a,b}, (Finset.card_insert_le a {b}).trans (by simp), ?_⟩
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases le_abs.mp (hu v hv) with h | h
  · exact Or.inl (ha v hv h)
  · exact Or.inr (hb v hv (by linarith))

end Scalar.Nest
