import Scalar.FastDirection

/-! Logarithmic derivatives of growing terms on a fast block. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Topology

variable {d n : ℕ} {c : Ang d} {h j k : ℕ} {G H U : Term d}
  {D : Point d → Point d} {e : Ang n →L[ℝ] Ang d} {v : Ang n} {q : ℚ}

def scale (q : ℚ) (H : Term d) : Term d := fun p => p.1 ^ (q:ℝ) * Real.exp (H p)

theorem log_rule (D : Point d → Point d) (hg : Tame c h G) (hh : Tame c j H)
    (hu : Tame c k U) (hn : ∀ᶠ p in tube c, U p ≠ 0)
    (he : G =ᶠ[tube c] scale q H * U) :
    ∀ᶠ p in tube c, along D H p =
      along D G p / G p - q * ((D p).1 / p.1) - along D U p / U p := by
  filter_upwards [positive_time c,hg.path D,hh.path D,hu.path D,hn,within_tube he]
    with p ht dg dh du hnp hep
  unfold PathD at *
  have ht' : HasDerivAt (fun s : ℝ => (p+s • D p).1) (D p).1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (D p).1).const_add p.1
  have hp := ((ht'.rpow_const (p := (q:ℝ)) (Or.inl (by simpa using ht.ne'))).mul dh.exp).mul du
  have hd : Tendsto (fun s : ℝ => p+s • D p) (𝓝 0) (𝓝 p) := by
    simpa using! (show Continuous (fun s : ℝ => p+s • D p) by fun_prop).tendsto 0
  have de := dg.unique (hp.congr_of_eventuallyEq (hd.eventually hep))
  simp only [zero_smul,add_zero,Real.rpow_sub_one ht.ne'] at de
  rw [de,hep.self_of_nhds]
  simp only [Pi.mul_apply,scale,zero_smul,add_zero]
  have hq := (Real.rpow_pos_of_pos ht (q:ℝ)).ne'
  have hE := (Real.exp_pos (H p)).ne'
  field_simp
  ring

def Unbounded (c : Ang d) (G : Term d) := Grows c G ∨ Grows c (-G)

theorem Grows.near (h : Grows c G) : ∀ᶠ y in 𝓝 c, Grows y G := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact (move_center h).mono fun _ he => ⟨a,b,ha,hb,he⟩

theorem Unbounded.near (h : Unbounded c G) : ∀ᶠ y in 𝓝 c, Unbounded y G := by
  rcases h with h|h
  · exact h.near.mono fun _ hy => Or.inl hy
  · exact h.near.mono fun _ hy => Or.inr hy

theorem Unbounded.ratio (hb : Bounded c H) (h : Unbounded c G) :
    Tendsto (fun p => H p / G p) (tube c) (𝓝 0) := by
  have ht : Tendsto (fun p => (G p)⁻¹) (tube c) (𝓝 0) := by
    rcases h with h|h
    · exact h.tendsto.inv_tendsto_atTop
    · simpa using! h.tendsto.inv_tendsto_atTop.neg
  obtain ⟨b,hb⟩ := hb
  simpa [div_eq_inv_mul] using! ht.zero_mul_isBoundedUnder_le (g := H)
    (isBoundedUnder_of_eventually_le (a := b) (by simpa [Function.comp_def] using hb))

theorem shift_small (c : Ang d) (e : Ang n →L[ℝ] Ang d) :
    Tendsto (fun z => c + e z) (𝓝 0) (𝓝 c) := by
  simpa using! (show Continuous (fun z => c + e z) by fun_prop).tendsto 0

theorem Fast.log_limits (hd : Fast c D e v) (hc : Trichotomy c)
    (hg : Tame c h G) (hh : Tame c j H) (hu : Tame c k U)
    (hb : Bounded c (along D G)) (hn : Unbounded c G)
    (he : G =ᶠ[tube c] scale q H * U)
    {u : Ang d → ℝ} (hl : LocalLimits c U u) (ha : AnalyticAt ℝ u c) (hu0 : u c ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : Ang n), let w := c + e z
      Tendsto (along D H) (tube w) (𝓝 (0 - fderiv ℝ u w (e v) / u w)) := by
  have hr := log_rule D hg hh hu (hl.center.eventually (eventually_ne_nhds hu0)) he
  have ht := shift_small c e
  filter_upwards [ht.eventually hb.near,ht.eventually hn.near,ht.eventually hl,
    ht.eventually (ha.continuousAt.eventually (eventually_ne_nhds hu0)),ht.eventually (move_center hr),
    hd.limit_on_slice hc hu hl ha] with z h1 h2 h3 h4 h5 h6
  have h := ((h2.ratio h1).sub ((hd.slice z).1.const_mul (q:ℝ))).sub (h6.div h3 h4)
  rw [mul_zero,sub_zero] at h
  exact h.congr' (EventuallyEq.symm h5)

def Fixed (e : Ang n →L[ℝ] Ang d) (H : Term d) : Prop :=
  ∀ p z, H (p.1,p.2 + e z) = H p

theorem Fast.log_rigid (hd : Fast c D e v) (hc : Trichotomy c)
    (hg : Tame c h G) (hh : Tame c j H) (hu : Tame c k U)
    (hb : Bounded c (along D G)) (hn : Unbounded c G)
    (he : G =ᶠ[tube c] scale q H * U) (hi : Fixed e H)
    {u : Ang d → ℝ} (hl : LocalLimits c U u) (ha : AnalyticAt ℝ u c) (hu0 : u c ≠ 0)
    (hu' : Coefficient c u) : ∀ᶠ z in 𝓝 (0 : Ang n), u (c+e z) = u c := by
  have hr := hd.log_limits hc hg hh hu hb hn he hl ha hu0
  have hr0 := hr.self_of_nhds
  simp only [map_zero,add_zero] at hr0
  refine (hu'.rigid hd.block hd.irr hu0 (k := fderiv ℝ u c (e v) / u c) ?_).2
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using! (show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0
  have ht' := (shift_small c e).comp ht
  filter_upwards [ht.eventually hr,ht'.eventually (ha.continuousAt.eventually (eventually_ne_nhds hu0)),
    ht'.eventually ha.eventually_analyticAt,ht'.eventually hh.near] with t h1 h2 h3 h4
  let z := t • v
  have ht2 := (h1.comp (move_limit c (e z)))
  have h5 : Tendsto (along D H) (tube c) (𝓝 (0 - fderiv ℝ u (c+e z) (e v) / u (c+e z))) := by
    apply ht2.congr'
    filter_upwards [hh.path D,(move_limit c (e z)).eventually (h4.path D)] with p dp dp'
    apply HasDerivAt.unique dp'
    apply HasDerivAt.congr_of_eventuallyEq dp
    refine Eventually.of_forall fun s => ?_
    change H ((p.1,p.2 + e z) + s • D (p.1,p.2 + e z)) = H (p+s • D p)
    rw [hd.independent,← hi (p+s • D p) z]
    congr 1; ext <;> simp [add_right_comm]
  have h6 := tendsto_nhds_unique hr0 h5
  change u (c+e z) ≠ 0 at h2
  change AnalyticAt ℝ u (c+e z) at h3
  have eq : fderiv ℝ u c (e v) / u c * u (c+e z) = fderiv ℝ u (c+e z) (e v) := by
    rw [sub_right_inj.mp h6,div_mul_cancel₀ _ h2]
  simp only [z,map_smul] at h3 eq
  rw [eq]
  exact h3.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (show
    HasDerivAt (fun t : ℝ => c+t • e v) (e v) t by
      simpa using ((hasDerivAt_id' t).smul_const (e v)).const_add c)

end Scalar.Tail.Asymptotic
