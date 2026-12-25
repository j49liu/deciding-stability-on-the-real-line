import Scalar.AnalyticDecision
import Scalar.CompactDerivative
import Mathlib.Analysis.Calculus.Taylor

/-!
# Computing the order at a regular point

The search only requires correct decisions through the first nonzero
derivative. Its correctness includes the exact order and a closed
expression for the leading coefficient.
-/

namespace Scalar

open Nat Set Filter
open scoped Topology

/-- Search for the first negative answer. The behavior of later tests
does not enter the specification. -/
theorem first_no (c : Nat.Partrec.Code) (g : ℕ → ℕ → ℕ) (hg : Primrec₂ g) :
    ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ x k : ℕ,
      (∀ n ≤ k, ∃ b ∈ c.eval (g x n), b = 1 ↔ n < k) → k ∈ f x := by
  let p : ℕ → ℕ →. Bool := fun x n ↦ (c.eval (g x n)).map fun b ↦ decide (b ≠ 1)
  have hp : Partrec₂ p := by
    have hm : Primrec (fun b : ℕ ↦ decide (b ≠ 1)) :=
      (Primrec.eq.comp Primrec.id (.const 1)).not.decide
    exact (Nat.Partrec.Code.eval_part.comp (.const c) (hg.comp .fst .snd).to_comp).map
      (hm.comp Primrec.snd).to₂.to_comp
  refine ⟨_,Partrec.rfind hp,fun x k h ↦ ?_⟩
  have ht : true ∈ p x k := by
    obtain ⟨b,hb,he⟩ := h k le_rfl
    exact (Part.mem_map_iff _).mpr ⟨b,hb,by simp [he]⟩
  have hf : ∀ {n}, n < k → false ∈ p x n := by
    intro n hn
    obtain ⟨b,hb,he⟩ := h n hn.le
    exact (Part.mem_map_iff _).mpr ⟨b,hb,by simp [he,hn]⟩
  have hd : (Nat.rfind (p x)).Dom :=
    Nat.rfind_dom.mpr ⟨k,ht,fun hn ↦ Part.dom_iff_mem.mpr ⟨_,hf hn⟩⟩
  obtain ⟨j,hj⟩ := Part.dom_iff_mem.mp hd
  rcases lt_trichotomy j k with hjk|rfl|hkj
  · exact (Bool.false_ne_true (Part.mem_unique (hf hjk) (Nat.rfind_spec hj))).elim
  · exact hj
  · exact (Bool.false_ne_true (Part.mem_unique (Nat.rfind_min hj hkj) ht)).elim

theorem order_derivatives {f : ℝ → ℝ} {k : ℕ} (ha : AnalyticAt ℝ f 0)
    (hk : analyticOrderAt f 0 = k) (n : ℕ) (hn : n ≤ k) :
    iteratedDeriv n f 0 = 0 ↔ n < k := by
  induction k generalizing n f with
  | zero =>
    have := Nat.eq_zero_of_le_zero hn
    subst n
    simpa using ha.analyticOrderAt_eq_zero.mp (by simpa using hk)
  | succ k ih =>
    have hz := ha.analyticOrderAt_ne_zero.mp (by rw [hk]; simp)
    cases n with
    | zero => simp [hz]
    | succ n =>
      rw [iteratedDeriv_succ',Nat.succ_lt_succ_iff]
      exact ih ha.deriv ((analyticOrderAt_deriv_eq_iff ha hz).mp (by simpa using hk))
        n (Nat.le_of_succ_le_succ hn)

theorem taylor_quotient {f : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (ha : AnalyticOnNhd ℝ f (uIcc 0 x))
    (hz : f 0 = 0) (hk : analyticOrderAt f 0 = k) (hx : x ≠ 0) :
    ∃ y, |y| ≤ |x| ∧ f x / x ^ k = iteratedDeriv k f y / k ! := by
  cases k with
  | zero =>
    exact ((ha 0 left_mem_uIcc).analyticOrderAt_ne_zero.mpr hz (by simpa using hk)).elim
  | succ n =>
    have ht : taylorWithinEval f n (uIcc 0 x) 0 x = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin := Finset.mem_range.mp hi
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
        (ha 0 left_mem_uIcc).contDiffAt left_mem_uIcc, (order_derivatives (ha 0 left_mem_uIcc)
          hk i hin.le).mpr hin,smul_zero]
    obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := n)
      hx.symm (ha.contDiffOn (uniqueDiffOn_uIcc hx.symm))
    refine ⟨y,?_,?_⟩
    · rcases hx.lt_or_gt with h|h
      · rw [uIoo_of_ge h.le] at hy
        rw [abs_of_neg hy.2, abs_of_neg h]
        exact neg_le_neg hy.1.le
      · rw [uIoo_of_le h.le] at hy
        rw [abs_of_pos hy.1, abs_of_pos h]
        exact hy.2.le
    · rw [ht,sub_zero,sub_zero] at he
      rw [he]
      field_simp

namespace Expr

def RegularInput (a : Expr) := a.Everywhere ∧ a.eval 0 = 0

theorem RegularInput.field_eq {a : Expr} (h : a.RegularInput) : a.field = a.eval := by
  funext x
  by_cases hx : x = 0 <;> simp [field,hx,h.2]

theorem RegularInput.analytic {a : Expr} (h : a.RegularInput) : a.AnalyticInput :=
  AnalyticReduction.input_of_defined h.1 h.2

theorem regularInput_iff {a : Expr} :
    a.RegularInput ↔ a.AnalyticInput ∧ a.Defined 0 := by
  refine ⟨fun h ↦ ⟨h.analytic,h.1 0⟩,fun ⟨ha,hd⟩ ↦ ⟨?_,?_⟩⟩
  · intro x
    by_cases hx : x = 0
    · rwa [hx]
    · exact ha.1 x hx
  · have he : a.field =ᶠ[𝓝[≠] (0:ℝ)] a.eval := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ite_eq_right hx
    have hf := ha.2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hg := (analyticAt_eval hd).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact (tendsto_nhds_unique hg (hf.congr' he)).trans a.field_zero

theorem Defined.near {a : Expr} {x : ℝ} (h : a.Defined x) :
    ∀ᶠ y in 𝓝 x, a.Defined y := by
  induction a with
  | nat k | var => exact .of_forall (fun _ ↦ trivial)
  | add a b ha hb | sub a b ha hb | mul a b ha hb => exact (ha h.1).and (hb h.2)
  | exp a ha | sin a ha => exact ha h
  | div a b ha hb =>
    exact (ha h.1).and ((hb h.2.1).and
      ((analyticAt_eval h.2.1).continuousAt.eventually_ne h.2.2))

theorem Defined.jet {a : Expr} {x : ℝ} (h : a.Defined x) (k : ℕ) :
    ((Expr.diff^[k]) a).Defined x := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact diff_defined ih

theorem Defined.jet_eval {a : Expr} {x : ℝ} (h : a.Defined x) (k : ℕ) :
    ((Expr.diff^[k]) a).eval x = iteratedDeriv k a.eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have he : ((Expr.diff^[k]) a).eval =ᶠ[𝓝 x] iteratedDeriv k a.eval :=
      h.near.mono fun _ hy ↦ ih hy
    rw [Function.iterate_succ_apply',iteratedDeriv_succ,← he.deriv_eq,(diff_correct (h.jet k)).deriv]

/-- Remove every free occurrence of the variable from the derivative
before dividing by the factorial. -/
def coefficient (a : Expr) (k : ℕ) :=
  div (AnalyticReduction.freeze ((Expr.diff^[k]) a)) (nat k.factorial)

theorem Defined.coefficient_defined {a : Expr} (h : a.Defined 0) (k : ℕ) :
    (a.coefficient k).Everywhere :=
  fun x ↦ ⟨AnalyticReduction.freeze_defined (h.jet k) x,trivial,
    by simpa [eval] using (Nat.factorial_pos k).ne'⟩

theorem Defined.coefficient_eval {a : Expr} (h : a.Defined 0) (k : ℕ) (x : ℝ) :
    (a.coefficient k).eval x = iteratedDeriv k a.eval 0 / k ! := by
  simp [coefficient,eval,h.jet_eval]

namespace Compiler

def jetCode (x k : ℕ) := definingCode x (k+1)
theorem jetCode_pr : Primrec₂ jetCode := (definingCode_pr.comp .fst (Primrec.succ.comp .snd)).to₂
theorem jetCode_spec (a : Expr) (k : ℕ) : jetCode a.code k = ((Expr.diff^[k]) a).code :=
  definingCode_spec a (k+1)

theorem factorial_pr : Primrec Nat.factorial := by
  have h : Primrec₂ (fun (_ : ℕ) (k : ℕ) ↦ k.factorial) := by
    apply (Primrec.nat_rec (f := fun _ : ℕ ↦ (1 : ℕ)) (.const _)
      (g := fun _ p ↦ (p.1 + 1) * p.2)
      ((Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp .snd))
        (Primrec.snd.comp .snd)).to₂)).of_eq
    intro _ k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun t ↦ (k+1) * t) ih
  exact h.comp (.const 0) .id

def coeffCode (x k : ℕ) := bin 5 (substituteCode (.nat 0) (jetCode x k)) (pair 0 k.factorial)

theorem coeffCode_pr : Primrec₂ coeffCode :=
  ((bin_pr 5).comp ((substituteCode_primrec (.nat 0)).comp (jetCode_pr.comp .fst .snd))
    ((tag_pr 0).comp (factorial_pr.comp .snd))).to₂

theorem coeffCode_spec (a : Expr) (k : ℕ) :
    coeffCode a.code k = (a.coefficient k).code := by
  rw [coeffCode,jetCode_spec, substituteCode_spec]
  rfl

end Compiler
end Expr

open Expr.Compiler

theorem regular_order (h : ZeroTest) :
    ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ a : Expr, a.Defined 0 → ∀ k : ℕ,
      analyticOrderAt a.eval 0 = k → k ∈ f a.code := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨f,hf,hf'⟩ := first_no c jetCode jetCode_pr
  refine ⟨f,hf,fun a ha k hk ↦ hf' a.code k (fun n hn ↦ ?_)⟩
  obtain ⟨b,hb,he⟩ := hc _ (ha.jet n)
  rw [jetCode_spec]
  refine ⟨b,hb,he.trans ?_⟩
  change ((Expr.diff^[n]) a).eval 0 = 0 ↔ _
  rw [ha.jet_eval]
  exact order_derivatives (Expr.analyticAt_eval ha) hk n hn

end Scalar
