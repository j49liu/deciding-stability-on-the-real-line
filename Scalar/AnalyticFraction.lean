import Scalar.AnalyticRepresentable

/-!
# Clearing arbitrary orders of poles

Every bounded quotient of two represented germs is represented again.
This removes the apparent singularities before the next transcendental
gate, with no restriction on the orders of the intermediate poles.
-/

namespace Scalar.Series
open Filter Set
open scoped Topology

def Frac (f : ℝ → ℝ) : Prop :=
  ∃ g h : ℝ → ℝ, Rep g ∧ Rep h ∧ ∀ᶠ x in 𝓝[≠] (0:ℝ), h x ≠ 0 ∧ g x = f x * h x

variable {f g : ℝ → ℝ}

theorem Rep.frac (hf : Rep f) : Frac f :=
  ⟨f,_,hf,show Rep (fun _ ↦ (1:ℝ)) from by
    simpa [Expr.eval] using Rep.const (c := .nat 1) trivial,
    .of_forall (fun _ ↦ ⟨one_ne_zero,(mul_one _).symm⟩)⟩

theorem Frac.add (hf : Frac f) (hg : Frac g) : Frac (f + g) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨u,v,hu,hv,k⟩ := hg
  refine ⟨_,_,(hp.mul hv).add (hu.mul hq),hq.mul hv,?_⟩
  filter_upwards [h,k] with x hx hy
  exact ⟨mul_ne_zero hx.1 hy.1,by simp [hx.2,hy.2]; ring⟩

theorem Frac.sub (hf : Frac f) (hg : Frac g) : Frac (f - g) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨u,v,hu,hv,k⟩ := hg
  refine ⟨_,_,(hp.mul hv).sub (hu.mul hq),hq.mul hv,?_⟩
  filter_upwards [h,k] with x hx hy
  exact ⟨mul_ne_zero hx.1 hy.1,by simp [hx.2,hy.2]; ring⟩

theorem Frac.mul (hf : Frac f) (hg : Frac g) : Frac (f * g) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨u,v,hu,hv,k⟩ := hg
  refine ⟨_,_,hp.mul hu,hq.mul hv,?_⟩
  filter_upwards [h,k] with x hx hy
  exact ⟨mul_ne_zero hx.1 hy.1,by simp [hx.2,hy.2]; ring⟩

theorem Frac.div (hf : Frac f) (hg : Frac g) (hn : ∀ᶠ x in 𝓝[≠] (0:ℝ), g x ≠ 0) :
    Frac (f / g) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨u,v,hu,hv,k⟩ := hg
  refine ⟨_,_,hp.mul hv,hq.mul hu,?_⟩
  filter_upwards [h,k,hn] with x hx hy hz
  have hne : u x ≠ 0 := hy.2.trans_ne (mul_ne_zero hz hy.1)
  refine ⟨mul_ne_zero hx.1 hne,?_⟩
  simp [hx.2,hy.2]
  field_simp

theorem lower_zero {k : ℕ} {v : ℝ}
    (h : Tendsto (fun x ↦ f x / x ^ k) (𝓝[≠] 0) (𝓝 v)) {i} (hi : i < k) :
    Tendsto (fun x ↦ f x / x ^ i) (𝓝[≠] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ ↦ x ^ (k-i)) (𝓝[≠] 0) (𝓝 0) := by
    have hh := (tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ))).pow (k-i)
    rw [zero_pow (Nat.sub_pos_of_lt hi).ne'] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have ht := h.mul hx
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [pow_sub₀ _ hx hi.le]
  field_simp

theorem Rep.finite_order (h : Rep f) (hn : ∀ᶠ x in 𝓝[≠] 0, f x ≠ 0) :
    ∃ (k : ℕ) (v : ℝ), v ≠ 0 ∧ Tendsto (fun x ↦ f x / x ^ k) (𝓝[≠] 0) (𝓝 v) := by
  obtain ⟨g,hg,he⟩ := h.extension
  have hf : analyticOrderAt g 0 ≠ ⊤ := by
    intro ht
    obtain ⟨x,hx,hy,hz⟩ := (he.and (hn.and
      ((analyticOrderAt_eq_top.mp ht).filter_mono nhdsWithin_le_nhds))).exists
    exact hy (hx.trans hz)
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hf
  obtain ⟨u,hu,hn,hq⟩ := hg.analyticOrderAt_eq_natCast.mp hk.symm
  refine ⟨k,u 0,hn,hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_⟩
  filter_upwards [he,hq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hy hn
  change x ≠ 0 at hn
  simp [hx,hy,mul_div_cancel_left₀ _ (pow_ne_zero k hn)]

theorem Frac.bounded (h : Frac f) (hb : ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0:ℝ), |f x| ≤ C) :
    Rep f := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  obtain ⟨k,v,hv,hk⟩ := hq.finite_order (he.mono fun _ hx ↦ hx.1)
  have ht : ∀ i < k, Tendsto (fun x ↦ p x / x ^ i) (𝓝[≠] 0) (𝓝 0) := by
    intro i hi
    have hb' : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℝ)) ((fun x ↦ ‖x‖) ∘ f) := by
      obtain ⟨C,hC⟩ := hb
      exact ⟨C,by simpa [Real.norm_eq_abs] using hC⟩
    apply ((lower_zero hk hi).zero_mul_isBoundedUnder_le hb').congr'
    filter_upwards [he] with x hx
    rw [hx.2]
    ring
  have hl := (hp.div_pow k ht).div (hq.div_pow k fun _ hi ↦ lower_zero hk hi) hv hk
  apply hl.congr
  filter_upwards [he,self_mem_nhdsWithin] with x hx hn
  change x ≠ 0 at hn
  simp only [Pi.div_apply,hx.2]
  have := hx.1
  field_simp

theorem admissible_frac {a : Expr} (h : a.Admissible) : Frac a.eval := by
  induction h with
  | nat n => exact (show Rep _ from ⟨_,_,Good.nat n,EventuallyEq.rfl⟩).frac
  | var => exact (show Rep _ from ⟨_,_,Good.var,EventuallyEq.rfl⟩).frac
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb
  | div _ _ hn ha hb => exact ha.div hb hn
  | sin _ hb ha => exact (ha.bounded hb).sin.frac
  | exp _ hb ha => exact (ha.bounded hb).exp.frac

theorem represented {a : Expr} (ha : a.AnalyticInput) (h : a.AdmissibleGerm) : Rep a.field := by
  obtain ⟨b,hb,he⟩ := h
  have he' : b.eval =ᶠ[𝓝[≠] 0] a.field := by
    filter_upwards [he,self_mem_nhdsWithin] with x hx hn
    exact hx.symm.trans (ite_eq_right hn).symm
  apply Rep.congr _ he'
  apply (admissible_frac hb).bounded
  have ht := (ha.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm
  rw [a.field_zero] at ht
  exact ⟨1,ht.abs.eventually_le_const (by simp)⟩

/-- The existential certificate needed for the radius search. Its
verification uses only ordinary point tests, a germ test and one
uniform enclosure for the final remainder. -/
theorem certificate_exists {a : Expr} (ha : a.AnalyticInput) (h : a.AdmissibleGerm)
    (hi : Isolated a.field) :
    ∃ (k : ℕ) (c u d : Expr), 0 < k ∧ c.Defined 0 ∧ c.eval 0 ≠ 0 ∧ Good u d ∧
      ∀ᶠ x in 𝓝[≠] (0:ℝ), a.eval x = x^k * (c.eval 0 + x*u.eval x) := by
  have hf := represented ha h
  have hn : ∀ᶠ x in 𝓝[≠] 0, a.field x ≠ 0 := by
    obtain ⟨r,hr,hs⟩ := hi
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) hr)] with x hx hy
    exact hs x hx (by simpa [Metric.mem_ball,Real.dist_eq] using hy)
  obtain ⟨k,v,hv,hk⟩ := hf.finite_order hn
  have hp : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hk
    simp only [pow_zero,div_one] at hk
    exact hv ((tendsto_nhds_unique hk (ha.2.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)).trans a.field_zero)
  obtain ⟨b,c,hbc,he⟩ := hf.div_pow k (fun _ hi ↦ lower_zero hk hi)
  obtain ⟨u,d,hu,he'⟩ := hbc.shift
  have hc := (tendsto_nhds_unique hbc.limit (hk.congr' he)).trans_ne hv
  refine ⟨k,c,u,d,hp,hbc.closed,hc,hu,?_⟩
  filter_upwards [he,he',self_mem_nhdsWithin] with x hx hx' hn
  change x ≠ 0 at hn
  have ht : a.eval x / x^k = b.eval x := by simpa [Expr.field,hn] using hx
  rw [← hx',← ht]
  field_simp

end Scalar.Series
