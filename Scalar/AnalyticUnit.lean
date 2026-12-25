import Scalar.AnalyticKernel

/-!
# An algebra of expressions closed under normalized differences

The two indices of Good are the raw expression and a closed expression
for its value after removal of the singularity. Only a centered argument
is passed to a Taylor remainder. Exponentials and sines of other terms
are accommodated by the addition formulas.
-/

namespace Scalar.Series
open Filter Set AnalyticReduction
open scoped Topology

inductive Good : Expr → Expr → Prop where
  | const {c} : Expr.Defined c 0 → Good (freeze c) (freeze c)
  | var : Good .var (.nat 0)
  | add {a b c d} : Good a c → Good b d → Good (.add a b) (.add c d)
  | sub {a b c d} : Good a c → Good b d → Good (.sub a b) (.sub c d)
  | mul {a b c d} : Good a c → Good b d → Good (.mul a b) (.mul c d)
  | div {a b c d} : Good a c → Good b d → d.eval 0 ≠ 0 → Good (.div a b) (.div c d)
  | ker {a c} (j n) : Good a c → c.eval 0 = 0 → a.NonzeroGerm →
      Good (kernel j a n) (coeff j n)

variable {a b c d : Expr}

theorem Good.nat (n : ℕ) : Good (.nat n) (.nat n) := .const (c := .nat n) trivial

theorem Good.closed (h : Good a c) : c.Defined 0 := by
  induction h with
  | const hc => exact freeze_defined hc 0
  | var => trivial
  | add _ _ ha hb | sub _ _ ha hb | mul _ _ ha hb => exact ⟨ha,hb⟩
  | div _ _ hn ha hb => exact ⟨ha,hb,hn⟩
  | ker j n _ _ _ _ => exact (coeff_spec j n).2 _

theorem Good.domain_limit (h : Good a c) :
    (∀ᶠ x in 𝓝[≠] (0 : ℝ), a.Defined x) ∧ Tendsto a.eval (𝓝[≠] 0) (𝓝 (c.eval 0)) := by
  induction h with
  | const hc =>
    refine ⟨.of_forall (freeze_defined hc),?_⟩
    simpa only [show (freeze _).eval = _ from funext (freeze_eval _)] using
      (tendsto_const_nhds (α := ℝ) (f := 𝓝[≠] (0:ℝ)) (x := (freeze _).eval 0))
  | var =>
    refine ⟨.of_forall fun _ ↦ trivial,?_⟩
    change Tendsto id _ (𝓝 ((0:ℕ):ℝ))
    rw [Nat.cast_zero]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  | add _ _ ha hb => exact ⟨ha.1.and hb.1,ha.2.add hb.2⟩
  | sub _ _ ha hb => exact ⟨ha.1.and hb.1,ha.2.sub hb.2⟩
  | mul _ _ ha hb => exact ⟨ha.1.and hb.1,ha.2.mul hb.2⟩
  | div _ _ hn ha hb => exact ⟨ha.1.and (hb.1.and (hb.2.eventually_ne hn)),ha.2.div hb.2 hn⟩
  | ker j n _ hz hn ha =>
    refine ⟨?_,kernel_limit j n ha.1 hn (by have ht := ha.2; rwa [hz] at ht)⟩
    filter_upwards [ha.1,hn] with x hx hx'
    exact kernel_defined j n hx hx'

theorem Good.limit (h : Good a c) : Tendsto a.eval (𝓝[≠] 0) (𝓝 (c.eval 0)) :=
  h.domain_limit.2

theorem analytic_extension {f : ℝ → ℝ} {v : ℝ} (hm : MeromorphicAt f 0)
    (ht : Tendsto f (𝓝[≠] 0) (𝓝 v)) :
    ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝[≠] 0] g :=
  hm.meromorphicOrderAt_nonneg_iff.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨v,ht⟩)

private theorem base_meromorphic (j : ℕ) (ha : Good a c) (hm : MeromorphicAt a.eval 0) :
    MeromorphicAt (base j a).eval 0 := by
  obtain ⟨g,hg,he⟩ := analytic_extension hm ha.limit
  unfold base
  split_ifs
  · apply hg.rexp.meromorphicAt.congr
    filter_upwards [he] with x hx
    simp [Expr.eval,hx]
  · apply (Real.analyticAt_sin.comp hg).meromorphicAt.congr
    filter_upwards [he] with x hx
    simp [Expr.eval,hx]
  · apply (Real.analyticAt_cos.comp hg).meromorphicAt.congr
    filter_upwards [he] with x hx
    simp [Expr.cosTerm_eval,hx]

theorem Good.meromorphic (h : Good a c) : MeromorphicAt a.eval 0 := by
  induction h with
  | const hc => exact (Expr.analyticAt_eval (freeze_defined hc 0)).meromorphicAt
  | var => exact (Expr.analyticAt_eval (a := .var) trivial).meromorphicAt
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb
  | div _ _ _ ha hb => exact ha.div hb
  | ker j n h _ _ hm =>
    induction n with
    | zero => exact base_meromorphic j h hm
    | succ n ih =>
      exact (ih.sub (Expr.analyticAt_eval ((coeff_spec j n).2 0)).meromorphicAt).div hm


theorem Good.shift (h : Good a c) : ∃ b d, Good b d ∧
    ∀ᶠ x in 𝓝[≠] (0:ℝ), a.eval x = c.eval 0 + x * b.eval x := by
  induction h with
  | const hc =>
    exact ⟨_,_,Good.nat 0,.of_forall fun _ ↦ by simp [Expr.eval]⟩
  | var =>
    exact ⟨_,_,Good.nat 1,.of_forall fun _ ↦ by simp [Expr.eval]⟩
  | add _ _ ia ib =>
    obtain ⟨u,_,hu,he⟩ := ia
    obtain ⟨v,_,hv,hf⟩ := ib
    refine ⟨_,_,hu.add hv,?_⟩
    filter_upwards [he,hf] with x hx hy
    simp only [Expr.eval,hx,hy]
    ring
  | sub _ _ ia ib =>
    obtain ⟨u,_,hu,he⟩ := ia
    obtain ⟨v,_,hv,hf⟩ := ib
    refine ⟨_,_,hu.sub hv,?_⟩
    filter_upwards [he,hf] with x hx hy
    simp only [Expr.eval,hx,hy]
    ring
  | mul ha hb ia ib =>
    obtain ⟨u,_,hu,he⟩ := ia
    obtain ⟨v,_,hv,hf⟩ := ib
    refine ⟨_,_,(hu.mul hb).add ((Good.const ha.closed).mul hv),?_⟩
    filter_upwards [he,hf] with x hx hy
    simp only [Expr.eval,freeze_eval,hx,hy]
    ring
  | div ha hb hn ia ib =>
    obtain ⟨u,_,hu,he⟩ := ia
    obtain ⟨v,_,hv,hf⟩ := ib
    have hd := Good.const hb.closed
    refine ⟨_,_,((hu.mul hd).sub ((Good.const ha.closed).mul hv)).div (hb.mul hd)
      (by simp [Expr.eval,hn]),?_⟩
    filter_upwards [he,hf,hb.limit.eventually_ne hn] with x hx hy hz
    simp only [Expr.eval,freeze_eval]
    field_simp
    rw [hx,hy]
    ring
  | @ker a c j n ha hz hn ia =>
    obtain ⟨u,_,hu,he⟩ := ia
    refine ⟨_,_,hu.mul (ha.ker j (n+1) hz hn),?_⟩
    filter_upwards [he,hn] with x hx hx'
    rw [hz,zero_add] at hx
    rw [Expr.eval,kernel,Expr.eval,Expr.eval,(coeff_spec j n).1.constant x,
      ← mul_assoc,← hx]
    field_simp
    ring

end Scalar.Series
