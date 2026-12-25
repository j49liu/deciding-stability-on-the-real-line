import Scalar.AnalyticRecognize

/-!
# Removing the pole after a positive meromorphic membership test

Clearing a pole by an unknown power of x is enough. A successful
linear remainder enclosure certifies that the chosen power works.
Comparison with the computed order then distinguishes a finite limit
from a pole.
-/
noncomputable section
namespace Scalar.Recognition

open Filter Scalar.Right Set Series Numeric
open scoped Topology

def shifted (a : Expr) (n : ℕ) := (monomial n).mul a
def lower (a : Expr) := a.div .var

variable {a : Expr}

theorem shift_regular (ha : a.Regular) (n : ℕ) : (shifted a n).Regular :=
  fun x hx ↦ ⟨(monomial_spec n x).1,ha x hx⟩

theorem lower_regular (ha : a.Regular) : (lower a).Regular :=
  fun x hx ↦ ⟨ha x hx,trivial,hx⟩

theorem shift_eval (a : Expr) (n : ℕ) (x : ℝ) :
    (shifted a n).eval x = x^n * a.eval x := by rw [shifted,Expr.eval,(monomial_spec n x).2]

theorem monomial_elt (n : ℕ) :
    j (elt (a := monomial n) (fun x _ ↦ (monomial_spec n x).1)) = X^n := by
  induction n with
  | zero =>
    rw [pow_zero,← map_one j]
    apply congrArg j
    apply (germ_eq (hg := Smooth.const 1)).mpr
    filter_upwards with x
    simp [(monomial_spec _ x).2]
  | succ n ih =>
    have hm : (monomial n).Regular := fun x _ ↦ (monomial_spec n x).1
    have hv : Expr.var.Regular := fun _ _ ↦ trivial
    refine (elt_mul hm hv (fun x _ ↦ (monomial_spec (n+1) x).1)).trans ?_
    rw [ih,pow_succ]
    rfl

theorem shifted_elt (ha : a.Regular) (n : ℕ) :
    j (elt (shift_regular ha n)) = X^n * j (elt ha) := by
  have hm : (monomial n).Regular := fun x _ ↦ (monomial_spec n x).1
  refine (elt_mul hm ha (shift_regular ha n)).trans ?_
  rw [monomial_elt]

theorem finite_shift (ha : a.Regular) (hm : j (elt ha) ∈ M) : ∃ n, Finite (shifted a n) := by
  obtain ⟨p,q,⟨v,hp⟩,hq,hn,he⟩ := hm
  obtain ⟨n,u,c,hu,hc,hq⟩ := factor hq hn
  refine ⟨n,(finite_iff (shift_regular ha n)).mpr ?_⟩
  rw [shifted_elt ha,he,hq]
  have hX := X_ne
  have hne := hu.ne hc
  rw [show X^n * (p/(X^n*u)) = p/u by field_simp]
  exact ⟨_,hp.div hu hc⟩

theorem meromorphic (sc : Schanuel) (ha : a.Regular) (hm : j (elt ha) ∈ M) :
    MeromorphicAt a.eval 0 := by
  obtain ⟨n,hn⟩ := finite_shift ha hm
  obtain ⟨f,hf,he⟩ := hn.two_sided sc (shift_regular ha n)
  have hx : AnalyticAt ℝ (fun x : ℝ ↦ x^n) 0 := analyticAt_id.pow _
  apply (hf.meromorphicAt.div hx.meromorphicAt).congr
  filter_upwards [he,self_mem_nhdsWithin] with x he hx
  rw [Pi.div_apply,← he,shift_eval,mul_div_cancel_left₀ _ (pow_ne_zero _ (show x ≠ 0 from hx))]

theorem analytic_shift (sc : Schanuel) (ha : a.Regular) (hm : j (elt ha) ∈ M) :
    ∃ n, (shifted a n).AnalyticInput := by
  obtain ⟨n,hn⟩ := finite_shift ha hm
  obtain ⟨f,hf,he⟩ := hn.two_sided sc (shift_regular ha n)
  refine ⟨n+1,shift_regular ha _,?_⟩
  have hx : AnalyticAt ℝ id (0:ℝ) := analyticAt_id
  apply (hx.mul hf).congr
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
  · filter_upwards [he,self_mem_nhdsWithin] with x ht hx
    rw [Pi.mul_apply,← ht,Expr.field,ite_eq_right (show x ≠ 0 from hx),shift_eval,shift_eval,pow_succ]
    simp only [id_eq]; ring
  · simp

theorem lower_iff (sc : Schanuel) (ha : a.Regular) :
    Finite (lower a) ↔ a.AnalyticInput := by
  constructor
  · intro hf
    obtain ⟨g,hg,he⟩ := hf.two_sided sc (lower_regular ha)
    refine ⟨ha,((analyticAt_id (𝕜 := ℝ) (z := (0:ℝ))).mul hg).congr ?_⟩
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [he,self_mem_nhdsWithin] with x ht hx
      rw [Pi.mul_apply,← ht,Expr.field,ite_eq_right (show x ≠ 0 from hx)]
      exact mul_div_cancel₀ _ (show x ≠ 0 from hx)
    · simp
  · intro hf
    obtain ⟨p,hp⟩ := hf.2
    have hq := hp.has_fpower_series_dslope_fslope.analyticAt
    refine ⟨_,hq,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := (show 0 < x from hx).ne'
    simp [lower,Expr.eval,dslope_of_ne _ hx',slope_def_field,Expr.field,hx']


theorem shift_isolated
    (hn : ¬ ∀ x, x ≠ 0 → a.eval x = 0) {m : ℕ} (hs : (shifted a m).AnalyticInput) :
    Isolated (shifted a m).field := by
  apply (analytic_isolated_iff hs.2 (shifted a m).field_zero hs.lipschitz).mpr
  intro hz
  apply hn
  intro x hx
  have ht := hs.zero_iff.mpr hz x hx
  rw [shift_eval] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hx)

theorem output_finite (sc : Schanuel) (ha : a.Regular) (hm : MeromorphicAt a.eval 0)
    {m : ℕ} {q : JetData} (h : JetData.Output q (shifted a m).field) :
    Finite a ↔ m ≤ q.1 := by
  obtain ⟨c,_,_,_,_,_,ht,hb⟩ := h
  have he : (fun x ↦ (shifted a m).field x / x^m) =ᶠ[P] a.eval := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ 0 at hx
    rw [Expr.field,ite_eq_right hx,shift_eval,mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
  constructor
  · intro hf
    by_contra! hlt
    obtain ⟨u,hu,hg⟩ := hf.two_sided sc ha
    have hm' := (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.trans hg).symm
    exact hb.coeff_ne (tendsto_nhds_unique ht (lower_zero hm' hlt))
  · intro hle
    have hl : ∃ c, Tendsto a.eval P (𝓝 c) := by
      rcases hle.eq_or_lt with h|h
      · rw [← h] at ht
        exact ⟨_,ht.congr' he⟩
      · exact ⟨_,(lower_zero ht h).congr' he⟩
    obtain ⟨_,hl⟩ := hl
    obtain ⟨u,hu,hg⟩ := analytic_extension hm hl
    exact ⟨u,hu,hg.filter_mono (nhdsGT_le_nhdsNE _)⟩

theorem validate_analytic (sc : Schanuel) (ha : a.Regular) (hm : MeromorphicAt a.eval 0)
    {g : Nat.Partrec.Code} (hg : Presentation.GermMachine g)
    {k t i : ℕ} {c p : Expr}
    (h : validate g a.code k c.code i t (tag p,(raw p).code,box t p)) :
    a.AnalyticInput := by
  simp only [validate,residualCode_spec] at h
  obtain ⟨hk,hs,hv,he⟩ := h
  have hr := (enclosure_sound (residual a c (raw p) k) (n := t)
    (Box.pt_contains (1,0,i)) hv).1
  obtain ⟨b,hb,hb'⟩ := hg _ _ hr
  have hz := hb'.mp (Part.mem_unique hb (Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr he)))
  have hfm : MeromorphicAt a.field 0 := by
    apply hm.congr
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_right hx).symm
  apply And.intro ha
  apply hfm.analyticAt
  rw [continuousAt_iff_punctured_nhds,a.field_zero]
  have ht : Tendsto (fun x ↦ a.field x / x ^ k) P (𝓝 (c.eval 0)) := by
    rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_abs_tendsto_zero]
    have hl := ((tendsto_id (x := 𝓝 (0:ℝ))).abs.mul_const (val (mag (box t p)))).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [abs_zero,zero_mul] at hl
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hl
    have hp : (0:ℝ) < radius t := by exact_mod_cast radius_pos t
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) hp)] with x hx hw
    exact extend_estimate sc ha hr hz hs.1 (x := x) hx (by simpa [Metric.mem_ball,Real.dist_eq] using hw)
  simpa using lower_zero ht hk

theorem accepted_iff (sc : Schanuel) (ha : a.Regular) (hm : MeromorphicAt a.eval 0)
    {g : Nat.Partrec.Code} (hg : Presentation.GermMachine g)
    {m z : ℕ} (h : accepts g (shifted a m).code z) : Finite a ↔ m ≤ (unpack z).1 := by
  have hm' : MeromorphicAt (shifted a m).eval 0 := by
    have hx : AnalyticAt ℝ (fun x : ℝ ↦ x^m) 0 := analyticAt_id.pow _
    simpa only [show (shifted a m).eval = _ from funext (shift_eval a m)] using
      hx.meromorphicAt.fun_mul hm
  have hv := h
  simp only [accepts,compile_decode] at hv
  rw [← Expr.Compiler.code_decode (unpack z).2.1] at hv
  have hs := validate_analytic sc (shift_regular ha m) hm' hg hv
  exact output_finite sc ha hm (accepts_sound sc hg hs h)

end Scalar.Recognition
