import Scalar.AnalyticCode
import Scalar.AnalyticBasic
import Scalar.GermProgram
import Scalar.GermSamples

/-!
# Uniform recognition of the zero germ

The same machine works at every regular point of its input, and receives
only the expression code. The uniformity of the code also proves that a
zero germ at one regular point vanishes at all other regular points.
-/

namespace Scalar.Germ

open Nat.Partrec (Code)
open Nat.Partrec.Code Filter MExpr
open scoped Topology

def Correct (c : Code) (a : MExpr) (r : Point) : Prop :=
  ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ ∀ᶠ x in 𝓝 r, a.eval x = 0)

variable {c : Code} {d : ℕ} {r : Point}

private theorem query_spec (ih : ∀ a : MExpr, depth a < d → ∀ {r}, a.Defined r → Correct c a r)
    {x y : ℕ} (hx : Small r d x) (hy : Small r d y) :
    (∀ᶠ t in atTop, (query c t x y).isSome = true) ∧
    ∀ t, (query c t x y).isSome = true →
      (query c t x y = some 1 ↔ ∀ᶠ z in 𝓝 r, realVal z x = realVal z y) := by
  by_cases hn : x = y
  · subst y
    simp [query]
  have hd : 0 < d := by
    by_cases h₁ : x = 0
    · exact hy.pos fun h₂ => hn (h₁.trans h₂.symm)
    · exact hx.pos h₁
  let a := MExpr.sub (readMulti x) (readMulti y)
  have ha : depth a < d := max_lt (hx.depth_lt hd) (hy.depth_lt hd)
  have he : a.code = minus x y := by
    rw [show a.code = minus (readMulti x).code (readMulti y).code from rfl,hx.decode.1,hy.decode.1]
  obtain ⟨b,hb,h₀⟩ := ih a ha (r := r) ⟨hx.decode.2.1,hy.decode.2.1⟩
  rw [he] at hb
  simp only [query,ite_eq_right hn]
  constructor
  · obtain ⟨k,hk⟩ := evaln_complete.mp hb
    filter_upwards [eventually_ge_atTop k] with t ht
    rw [Option.mem_def.mp (evaln_mono ht hk)]
    rfl
  · intro t ht
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    have hmem : v ∈ evaln t c (minus x y) := Option.mem_def.mpr hv
    have hvb := Part.mem_unique (evaln_sound hmem) hb
    rw [hv,hvb,Option.some.injEq,h₀]
    simp only [a,MExpr.eval,sub_eq_zero,realVal]

private theorem eventual_ready (ih : ∀ a : MExpr, depth a < d → ∀ {r}, a.Defined r → Correct c a r)
    {s : Terms} (hs : Below r d s) : ∀ᶠ t in atTop, ready c t s = true := by
  simp only [ready,List.all_eq_true,compared,Bool.and_eq_true]
  apply (eventually_all_finite s.finite_toSet).mpr
  intro u hu
  apply (eventually_all_finite s.finite_toSet).mpr
  intro v hv
  exact (query_spec ih (hs u hu).1 (hs v hv).1).1.and
    (query_spec ih (hs u hu).2 (hs v hv).2).1

private theorem arg_continuous {s : Terms} (hs : Below r d s) {u : Atom} (hu : u ∈ s) :
    ContinuousAt (fun x => arg x u) r := by
  have hf := Complex.continuous_ofReal.continuousAt.comp
    (MExpr.continuousAt (hs u hu).1.decode.2.1)
  have hg := Complex.continuous_ofReal.continuousAt.comp
    (MExpr.continuousAt (hs u hu).2.decode.2.1)
  exact hf.add (hg.mul continuousAt_const)

private theorem agree_correct {a : MExpr}
    (ih : ∀ b : MExpr, depth b < depth a → ∀ {r}, b.Defined r → Correct c b r)
    {t : ℕ} (hr : ready c t (expand a).1 = true) :
    Refines {x | a.Defined x} (Matches (agree c t) (expand a).1) := by
  simp only [ready,List.all_eq_true,compared,Bool.and_eq_true] at hr
  unfold Matches
  apply Refines.forall_list
  intro u hu
  apply Refines.forall_list
  intro v hv
  apply Refines.equality (fun _ hx => arg_continuous (expand_spec a hx).num hu)
    (fun _ hx => arg_continuous (expand_spec a hx).num hv)
  intro r hr'
  obtain ⟨hr₁,hr₂⟩ := hr u hu v hv
  have hs := (expand_spec a hr').num
  have hx := (query_spec ih (hs u hu).1 (hs v hv).1).2 t hr₁
  have hy := (query_spec ih (hs u hu).2 (hs v hv).2).2 t hr₂
  simp only [agree,Bool.and_eq_true,decide_eq_true_eq,arg_eq,hx,hy,eventually_and]

/-- Recursive comparisons strictly decrease exponential nesting depth. -/
theorem correct (sc : Schanuel) (hfix : c.eval = run c) (a : MExpr) (ha : a.Defined r) :
    Correct c a r := by
  induction a using WellFounded.induction (measure depth).wf generalizing r with
  | h a ih =>
    have ih' : ∀ b : MExpr, depth b < depth a → ∀ {r}, b.Defined r → Correct c b r := ih
    have hs := (expand_spec a ha).num
    have hterm : (c.eval a.code).Dom := by
      rw [hfix,run,Nat.rfindOpt_dom]
      obtain ⟨t,ht⟩ := (eventual_ready ih' hs).exists
      refine ⟨t,(bif cancel (agree c t) (expand a).1 then 1 else 0),?_⟩
      simp only [trial,compile_code,ht,Bool.cond_true,Option.mem_def]
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hterm
    refine ⟨b,hb,?_⟩
    rw [hfix,run] at hb
    obtain ⟨t,ht⟩ := Nat.rfindOpt_spec hb
    cases hr : ready c t (expand a).1 with
    | false => simp [trial,compile_code,hr] at ht
    | true =>
      simp only [trial,compile_code,hr,Bool.cond_true,Option.mem_def,Option.some.injEq] at ht
      rw [← ht,← sample_test sc ha (agree_correct ih' hr)]
      cases cancel (agree c t) (expand a).1 <;> decide

end Scalar.Germ

namespace Scalar
open Filter
open scoped Topology

/-- A single program recognizes the zero germ at every regular point,
for every finite number of variables. -/
theorem Schanuel.multiGerm (sc : Schanuel) :
    ∃ c : Nat.Partrec.Code, ∀ (a : MExpr) (r : MExpr.Point), a.Defined r →
      ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ ∀ᶠ x in 𝓝 r, a.eval x = 0) := by
  obtain ⟨c,hc⟩ := Germ.program
  exact ⟨c,fun a _ ha => Germ.correct sc hc a ha⟩

/-- Germ identities transfer to every regular point, including points in
different components of the regular domain. -/
theorem Schanuel.multiTransport (sc : Schanuel) {a : MExpr} {r y : MExpr.Point}
    (hr : a.Defined r) (hy : a.Defined y) (h : ∀ᶠ x in 𝓝 r, a.eval x = 0) :
    ∀ᶠ x in 𝓝 y, a.eval x = 0 := by
  obtain ⟨c,hc⟩ := sc.multiGerm
  obtain ⟨u,hu,hr'⟩ := hc a r hr
  obtain ⟨v,hv,hy'⟩ := hc a y hy
  exact hy'.mp ((Part.mem_unique hv hu).trans (hr'.mpr h))

/-- The univariate identity test works at any regular point. The input
need not contain the point itself. -/
theorem Schanuel.germ (sc : Schanuel) :
    ∃ c : Nat.Partrec.Code, ∀ (a : Expr) (r : ℝ), a.Defined r →
      ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ ∀ᶠ x in 𝓝 r, a.eval x = 0) := by
  obtain ⟨c,hc⟩ := sc.multiGerm
  refine ⟨c,fun a r hr => ?_⟩
  let p : MExpr.Point := fun _ => r
  obtain ⟨b,hb,he⟩ := hc a.multi p ((a.multi_defined p).mpr hr)
  rw [Expr.multi_code] at hb
  simp only [Expr.multi_eval] at he
  refine ⟨b,hb,he.trans ⟨?_,?_⟩⟩
  · intro h
    have hs : Continuous (fun y : ℝ => fun _ : ℕ => y) := continuous_pi fun _ => continuous_id
    exact (hs.tendsto r).eventually h
  · intro h
    exact ((continuous_apply 0).tendsto p).eventually h

/-- An analytic identity transfers even across disconnected real domains. -/
theorem Schanuel.transport (sc : Schanuel) {a : Expr} {r y : ℝ}
    (hr : a.Defined r) (hy : a.Defined y) (h : ∀ᶠ x in 𝓝 r, a.eval x = 0) :
    ∀ᶠ x in 𝓝 y, a.eval x = 0 := by
  obtain ⟨c,hc⟩ := sc.germ
  obtain ⟨u,hu,hr'⟩ := hc a r hr
  obtain ⟨v,hv,hy'⟩ := hc a y hy
  exact hy'.mp ((Part.mem_unique hv hu).trans (hr'.mpr h))

theorem Schanuel.germAt (sc : Schanuel) (r : ℝ) :
    Solves (fun a => a.Defined r) (fun a => ∀ᶠ x in 𝓝 r, a.eval x = 0) := by
  obtain ⟨c,hc⟩ := sc.germ
  exact ⟨c,fun a ha => hc a r ha⟩

/-- Identity on the punctured real line, for the input language of the paper. -/
theorem Schanuel.germRegular (sc : Schanuel) :
    Solves (fun a => a.Regular) (fun a => ∀ x, x ≠ 0 → a.eval x = 0) := by
  obtain ⟨c,hc⟩ := sc.germ
  refine ⟨c,fun a ha => ?_⟩
  obtain ⟨b,hb,h⟩ := hc a 1 (ha 1 one_ne_zero)
  refine ⟨b,hb,h.trans ⟨?_,?_⟩⟩
  · intro hz x hx
    exact (sc.transport (ha 1 one_ne_zero) (ha x hx) hz).self_of_nhds
  · intro hz
    exact (continuousAt_id.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)).mono hz

end Scalar
