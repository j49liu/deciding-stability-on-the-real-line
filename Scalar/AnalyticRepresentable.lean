import Scalar.AnalyticUnit

/-!
# Expressing analytic germs by normalized remainders

The representation only has to be valid on a punctured neighborhood.
The reduction of sin and exp to centered arguments is by addition
formulas. Division by x uses the difference formula when the limit is zero.
-/

namespace Scalar.Series
open Filter Set
open scoped Topology

def Rep (f : ℝ → ℝ) : Prop := ∃ a c : Expr, Good a c ∧ f =ᶠ[𝓝[≠] 0] a.eval

variable {f g : ℝ → ℝ}

theorem Rep.congr (h : Rep f) (he : f =ᶠ[𝓝[≠] 0] g) : Rep g := by
  obtain ⟨a,c,ha,he'⟩ := h
  exact ⟨a,c,ha,he.symm.trans he'⟩

theorem Rep.extension (h : Rep f) : ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝[≠] 0] g := by
  obtain ⟨a,c,ha,he⟩ := h
  exact analytic_extension (ha.meromorphic.congr he.symm) (ha.limit.congr' he.symm)

theorem Rep.const {c : Expr} (h : c.Defined 0) : Rep (fun _ ↦ c.eval 0) :=
  ⟨_,_,Good.const h,.of_forall fun _ ↦ (AnalyticReduction.freeze_eval _ _).symm⟩

theorem Rep.add (h : Rep f) (k : Rep g) : Rep (f + g) := by
  obtain ⟨a,c,ha,he⟩ := h
  obtain ⟨b,d,hb,hf⟩ := k
  exact ⟨_,_,ha.add hb,he.add hf⟩

theorem Rep.sub (h : Rep f) (k : Rep g) : Rep (f - g) := by
  obtain ⟨a,c,ha,he⟩ := h
  obtain ⟨b,d,hb,hf⟩ := k
  exact ⟨_,_,ha.sub hb,he.sub hf⟩

theorem Rep.mul (h : Rep f) (k : Rep g) : Rep (f * g) := by
  obtain ⟨a,c,ha,he⟩ := h
  obtain ⟨b,d,hb,hf⟩ := k
  exact ⟨_,_,ha.mul hb,he.mul hf⟩

theorem Rep.div (h : Rep f) (k : Rep g) {v : ℝ} (hv : v ≠ 0)
    (ht : Tendsto g (𝓝[≠] 0) (𝓝 v)) : Rep (f / g) := by
  obtain ⟨a,c,ha,he⟩ := h
  obtain ⟨b,d,hb,hf⟩ := k
  have hn := (tendsto_nhds_unique hb.limit (ht.congr' hf)).trans_ne hv
  exact ⟨_,_,ha.div hb hn,he.div hf⟩

theorem Rep.div_var (h : Rep f) (ht : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    Rep (fun x ↦ f x / x) := by
  obtain ⟨a,c,ha,he⟩ := h
  obtain ⟨b,d,hb,hb'⟩ := ha.shift
  have hz := tendsto_nhds_unique ha.limit (ht.congr' he)
  refine ⟨_,_,hb,?_⟩
  filter_upwards [he,hb',self_mem_nhdsWithin] with x hx hx' hn
  rw [hx,hx',hz,zero_add,mul_div_cancel_left₀ _ (show x ≠ 0 from hn)]

theorem Rep.div_pow (h : Rep f) (k : ℕ) (ht : ∀ i < k,
    Tendsto (fun x ↦ f x / x ^ i) (𝓝[≠] 0) (𝓝 0)) :
    Rep (fun x ↦ f x / x ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ((ih (fun i hi ↦ ht i (Nat.lt_succ_of_lt hi))).div_var (ht k k.lt_succ_self)).congr
    filter_upwards with x
    rw [pow_succ,div_div]

private theorem centered {a c : Expr} (ha : Good a c) :
    Good (.sub a (AnalyticReduction.freeze c)) (.sub c (AnalyticReduction.freeze c)) :=
  ha.sub (.const ha.closed)

theorem Rep.exp (h : Rep f) : Rep (fun x ↦ Real.exp (f x)) := by
  obtain ⟨a,c,ha,he⟩ := h
  have hc := Rep.const (c := .exp c) ha.closed
  have hv := centered ha
  have hz : (c.sub (AnalyticReduction.freeze c)).eval 0 = 0 := by simp [Expr.eval]
  rcases hv.meromorphic.eventually_eq_zero_or_eventually_ne_zero with h0|hn
  · apply hc.congr
    filter_upwards [he,h0] with x hx hx'
    simp [Expr.eval,sub_eq_zero] at hx'
    simp [Expr.eval,hx,hx']
  · have hv' := hv.ker 0 0 hz hn
    apply (hc.mul (show Rep _ from ⟨_,_,hv',EventuallyEq.rfl⟩)).congr
    filter_upwards [he] with x hx
    simp [Expr.eval,kernel,base,hx,← Real.exp_add]

theorem Rep.sin (h : Rep f) : Rep (fun x ↦ Real.sin (f x)) := by
  obtain ⟨a,c,ha,he⟩ := h
  have hs := Rep.const (c := .sin c) ha.closed
  have hc := Rep.const (Expr.cosTerm_defined ha.closed)
  have hv := centered ha
  have hz : (c.sub (AnalyticReduction.freeze c)).eval 0 = 0 := by simp [Expr.eval]
  rcases hv.meromorphic.eventually_eq_zero_or_eventually_ne_zero with h0|hn
  · apply hs.congr
    filter_upwards [he,h0] with x hx hx'
    simp [Expr.eval,sub_eq_zero] at hx'
    simp [Expr.eval,hx,hx']
  · have hu := hv.ker 1 0 hz hn
    have hw := hv.ker 2 0 hz hn
    apply ((hs.mul (show Rep _ from ⟨_,_,hw,EventuallyEq.rfl⟩)).add
      (hc.mul (show Rep _ from ⟨_,_,hu,EventuallyEq.rfl⟩))).congr
    filter_upwards [he] with x hx
    simp [Expr.eval,kernel,base,hx,Expr.cosTerm_eval,← Real.sin_add]

end Scalar.Series
