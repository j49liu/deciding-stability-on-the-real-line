import Scalar.AnalyticRecipe
import Scalar.AnalyticSearch

/-!
# Soundness of finite remainder certificates

The certified auxiliary expression need not be defined on a full
interval. Any one regular sample makes its regular points dense by
identity transport. Continuity of the actual analytic output then
extends the inequality to the whole punctured interval.
-/

namespace Scalar
open Filter Set Numeric Nat
open scoped Topology

theorem Schanuel.frequent_defined (sc : Schanuel) {a : Expr} {r : ℝ}
    (ha : a.Defined r) (x : ℝ) : ∃ᶠ y in 𝓝 x, a.Defined y := by
  induction a generalizing x with
  | nat n | var => exact .of_forall fun _ ↦ trivial
  | sin a ih | exp a ih => exact ih ha x
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    intro hn
    obtain ⟨y,hy,h⟩ := ((ia ha.1 x).and_eventually hn.eventually_nhds).exists
    obtain ⟨z,hz,hz',hk⟩ := ((ib ha.2 y).and_eventually (hy.near.and h)).exists
    exact hk ⟨hz',hz⟩
  | div a b ia ib =>
    intro hn
    obtain ⟨y,hy,h⟩ := ((ia ha.1 x).and_eventually hn.eventually_nhds).exists
    obtain ⟨z,hz,hz',hk⟩ := ((ib ha.2.1 y).and_eventually (hy.near.and h.eventually_nhds)).exists
    have he : ∀ᶠ w in 𝓝 z, b.eval w = 0 := by
      filter_upwards [hz'.near,hz.near,hk] with w hw hw' hneg
      exact not_not.mp (fun hp ↦ hneg ⟨hw,hw',hp⟩)
    exact ha.2.2 (sc.transport hz ha.2.1 he).self_of_nhds

namespace Series
open AnalyticReduction

def monomial : ℕ → Expr
  | 0 => .nat 1
  | k+1 => .mul (monomial k) .var

theorem monomial_spec (k : ℕ) (x : ℝ) :
    (monomial k).Defined x ∧ (monomial k).eval x = x^k := by
  induction k with
  | zero => simp [monomial,Expr.Defined,Expr.eval]
  | succ k ih => exact ⟨⟨ih.1,trivial⟩,by rw [monomial,Expr.eval,ih.2,pow_succ]; rfl⟩

def residual (a c u : Expr) (k : ℕ) :=
  a.sub ((monomial k).mul ((freeze c).add (.mul .var u)))

theorem residual_expr (a c u : Expr) (k : ℕ) (x : ℝ) :
    (residual a c u k).eval x = 0 ↔ a.eval x = x^k * (c.eval 0 + x*u.eval x) := by
  simp [residual,Expr.eval,freeze_eval,(monomial_spec k x).2,sub_eq_zero]

/-- The linear bound on the normalized error. -/
theorem extend_estimate (sc : Schanuel) {a c p : Expr} {k t : ℕ} {r : ℝ}
    (ha : a.Regular) (hr : (residual a c (raw p) k).Defined r)
    (he : ∀ᶠ y in 𝓝 r, (residual a c (raw p) k).eval y = 0)
    (hv : (box t p).Valid) {x : ℝ} (hx : x ≠ 0) (hw : |x| < (radius t : ℝ)) :
    |a.field x / x ^ k - c.eval 0| ≤ |x| * val (mag (box t p)) := by
  by_contra! h
  have hf' : ContinuousAt a.field x := by
    apply (Expr.analyticAt_eval (ha x hx)).continuousAt.congr
    filter_upwards [continuousAt_id.eventually_ne hx] with y hy
    exact (ite_eq_right hy).symm
  have hf : ContinuousAt (fun y ↦ |a.field y / y ^ k - c.eval 0|) x :=
    ((hf'.div (continuousAt_id.pow k)
      (pow_ne_zero k hx)).sub continuousAt_const).abs
  have hg : ContinuousAt (fun y : ℝ ↦ |y| * val (mag (box t p))) x :=
    continuousAt_id.abs.mul continuousAt_const
  have hnear := (continuousAt_id.eventually_ne hx).and
    ((continuousAt_id.abs.eventually_lt continuousAt_const hw).and (hg.eventually_lt hf h))
  obtain ⟨y,hy,hy',hyw,hlt⟩ := ((sc.frequent_defined hr x).and_eventually hnear).exists
  have hy' : y ≠ 0 := hy'
  have he' := (residual_expr a c (raw p) k y).mp (sc.transport hr hy he).self_of_nhds
  have hb : |(raw p).eval y| ≤ val (mag (box t p)) := by
    simpa [mag] using (box_sound p (x := y) hyw.le hy.2.2.2.2 hv).bound
  have heq : a.field y / y^k - c.eval 0 = y * (raw p).eval y := by
    rw [Expr.field,ite_eq_right hy',he',mul_div_cancel_left₀ _ (pow_ne_zero _ hy'),
      add_sub_cancel_left]
  rw [heq,abs_mul] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem order_of_limit {f : ℝ → ℝ} {c : ℝ} {k : ℕ} (ha : AnalyticAt ℝ f 0)
    (hc : c ≠ 0) (ht : Tendsto (fun x ↦ f x / x ^ k) (𝓝[≠] 0) (𝓝 c)) :
    analyticOrderAt f 0 = k := by
  have hn : analyticOrderAt f 0 ≠ ⊤ := by
    intro he
    obtain ⟨x,hx,hy⟩ := ((ht.eventually_ne hc).and
      ((analyticOrderAt_eq_top.mp he).filter_mono nhdsWithin_le_nhds)).exists
    exact hx (by simp [hy])
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp hn
  obtain ⟨u,hu,hne,he⟩ := ha.analyticOrderAt_eq_natCast.mp hj.symm
  have hj' : Tendsto (fun x ↦ f x / x ^ j) (𝓝[≠] 0) (𝓝 (u 0)) := by
    apply (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hn
    change x ≠ 0 at hn
    simp [hx,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  rcases lt_trichotomy j k with h|rfl|h
  · exact (hne (tendsto_nhds_unique hj' (lower_zero ht h))).elim
  · exact hj.symm
  · exact (hc (tendsto_nhds_unique ht (lower_zero hj' h))).elim

def small (t : ℕ) (b c : Box) : Prop :=
  b.Valid ∧ c.Valid ∧
    ltQ (addQ (mulQ (mulQ (natQ 2) (1,0,t)) (mag b)) c.2.1) (absQ c.1)

theorem small_eventually {b c : ℕ → Box} {x y : ℝ}
    (hb : Box.Converges b atTop x) (hc : Box.Converges c atTop y) (hn : y ≠ 0) :
    ∀ᶠ t in atTop, small t (b t) (c t) := by
  have hm : Tendsto (fun t : ℕ ↦ val (1,0,t)) atTop (𝓝 0) := window_converges.radius
  have hlim := ((hm.const_mul 2).mul (mag_limit hb)).add hc.radius
  simp only [mul_zero,zero_mul,add_zero] at hlim
  filter_upwards [hb.good,hc.good,hlim.eventually_lt hc.center.abs (abs_pos.mpr hn)] with t hv hw ht
  exact ⟨hv,hw,by simpa [ltQ_iff] using ht⟩

theorem small_output (sc : Schanuel) {a c p : Expr} {k t : ℕ} {r : ℝ}
    (ha : a.AnalyticInput) (hr : (residual a c (raw p) k).Defined r)
    (he : ∀ᶠ y in 𝓝 r, (residual a c (raw p) k).eval y = 0)
    (hs : small t (box t p) (atZero c.code t)) (hk : 0 < k) :
    JetData.Output (k,(freeze c).code,t+1,decide (ltQ (atZero c.code t).1 (natQ 0))) a.field := by
  let v := c.eval 0
  let b := box t p
  let w := atZero c.code t
  obtain ⟨hd,hc⟩ := atZero_sound hs.2.1
  have hr' : (0:ℝ) < radius t := by exact_mod_cast radius_pos t
  have hr'' : (radius (t+1) : ℝ) < radius t := by
    simp only [radius,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hb : 0 ≤ val (mag b) := by
    obtain ⟨y,hy,hy'⟩ := ((sc.frequent_defined hr 0).and_eventually
      (Metric.ball_mem_nhds (0:ℝ) hr')).exists
    have hyw : |y| ≤ (radius t : ℝ) := by
      simpa [Real.dist_eq] using le_of_lt (show dist y 0 < _ from hy')
    have hh := (box_sound p hyw hy.2.2.2.2 hs.1).bound
    simpa only [b,mag,add_val,abs_val] using (abs_nonneg _).trans hh
  have hgap : 2 * (radius t : ℝ) * val (mag b) + val w.2.1 < |val w.1| := by
    have ht : val (1,0,t) = (radius t : ℝ) := by simp [val,radius]
    simpa only [ltQ_iff,add_val,mul_val,nat_val,Nat.cast_ofNat,abs_val,ht] using hs.2.2
  have hnear : |v - val w.1| ≤ val w.2.1 := hc
  have hsize : 2 * (radius t : ℝ) * val (mag b) < |v| := by
    have hm := abs_sub_le (val w.1) v 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hm
    linarith
  have hnn : 0 ≤ 2 * (radius t : ℝ) * val (mag b) := by positivity
  have hn := abs_pos.mp (hnn.trans_lt hsize)
  have ht : Tendsto (fun x ↦ a.field x / x ^ k) (𝓝[≠] 0) (𝓝 v) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
    have hl := ((tendsto_id (x := 𝓝 (0:ℝ))).abs.mul_const (val (mag b))).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [abs_zero,zero_mul] at hl
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) hr')] with x hx hw
    exact extend_estimate sc ha.1 hr he hs.1 (x := x) hx (by simpa [Metric.mem_ball,Real.dist_eq] using hw)
  refine ⟨freeze c,rfl,freeze_defined hd,Expr.freeze_closed c,?_⟩
  rw [freeze_eval]
  refine ⟨?_,order_of_limit ha.2 hn ht,ht,hk,hn,radius_pos _,?_⟩
  · simp only [decide_eq_true_eq,ltQ_iff,nat_val,Nat.cast_zero]
    change val w.1 < 0 ↔ v < 0
    have hm := abs_le.mp hnear
    rcases le_total (val w.1) 0 with h|h
    · rw [abs_of_nonpos h] at hgap
      exact iff_of_true (by linarith [abs_nonneg (v-val w.1)]) (by linarith)
    · rw [abs_of_nonneg h] at hgap
      exact iff_of_false (by linarith) (by linarith)
  · intro x hx hw
    have hh := hw.trans_lt hr''
    apply (extend_estimate sc ha.1 hr he hs.1 hx hh).trans_lt
    change |x| * val (mag b) < |v| / 2
    linarith [mul_le_mul_of_nonneg_right hh.le hb]

end Series
end Scalar
