import Scalar.AnalyticRegular
import Scalar.AnalyticAdmissible

/-!
# Taylor remainders as elementary expressions

For exp, sin and cos we retain the normalized remainder after n
Taylor terms. A further subtraction and division gives the next
remainder. The estimate is uniform in n and applies at all points
where the raw expression is defined.
-/

namespace Scalar.Series
open Nat Filter Set Complex
open scoped Topology

/-- Mode 0 selects exp, mode 1 selects sin, and subsequent modes select cos. -/
def base (j : ℕ) (a : Expr) : Expr :=
  if j = 0 then a.exp else if j = 1 then a.sin else a.cosTerm

def digit (p q n : ℕ) : Expr :=
  if n % 4 = p then .nat 1 else if n % 4 = q then .sub (.nat 0) (.nat 1) else .nat 0

def coeff (j n : ℕ) : Expr :=
  .div (if j = 0 then .nat 1 else if j = 1 then digit 1 3 n else digit 0 2 n)
    (.nat n.factorial)

def kernel (j : ℕ) (a : Expr) : ℕ → Expr
  | 0 => base j a
  | n+1 => .div (.sub (kernel j a n) (coeff j n)) a

theorem digit_spec (p q n : ℕ) : (digit p q n).ClosedTerm ∧ (digit p q n).Everywhere := by
  unfold digit
  split_ifs <;> exact ⟨rfl,fun _ ↦ by simp [Expr.Defined]⟩

theorem coeff_spec (j n : ℕ) : (coeff j n).ClosedTerm ∧ (coeff j n).Everywhere := by
  have h : (if j = 0 then Expr.nat 1 else if j = 1 then digit 1 3 n else digit 0 2 n).ClosedTerm ∧
      (if j = 0 then Expr.nat 1 else if j = 1 then digit 1 3 n else digit 0 2 n).Everywhere := by
    split_ifs
    · exact ⟨rfl,fun _ ↦ trivial⟩
    · exact digit_spec _ _ _
    · exact digit_spec _ _ _
  exact ⟨h.1.div (b := .nat _) rfl,fun x ↦ ⟨h.2 x,trivial,
    by simpa [Expr.eval] using (Nat.factorial_pos n).ne'⟩⟩

theorem kernel_defined (j n : ℕ) {a : Expr} {x : ℝ} (ha : a.Defined x) (hn : a.eval x ≠ 0) :
    (kernel j a n).Defined x := by
  induction n with
  | zero =>
    unfold kernel base
    split_ifs
    · exact ha
    · exact ha
    · exact Expr.cosTerm_defined ha
  | succ n ih => exact ⟨⟨ih,(coeff_spec j n).2 _⟩,ha,hn⟩

theorem kernel_subterm (j n : ℕ) {a : Expr} {x : ℝ}
    (h : (kernel j a n).Defined x) : a.Defined x := by
  cases n with
  | succ n => exact h.2.1
  | zero =>
    unfold kernel base at h
    split_ifs at h
    · exact h
    · exact h
    · exact h.2.2.1.1

private noncomputable def unit (j : ℕ) : ℂ := if j = 0 then 1 else I
private noncomputable def pick (j : ℕ) (z : ℂ) : ℝ := if j = 1 then z.im else z.re

private theorem pick_sub (j : ℕ) (x y : ℂ) :
    pick j (x - y) = pick j x - pick j y := by unfold pick; split <;> simp

private theorem pick_mul (j : ℕ) (x : ℂ) (y : ℝ) :
    pick j (x * y) = pick j x * y := by unfold pick; split <;> simp

private theorem I_pow_mod (n : ℕ) : I ^ n = I ^ (n % 4) := by
  have h4 : I ^ 4 = 1 := by norm_num [pow_succ]
  conv_lhs => rw [← Nat.mod_add_div n 4, pow_add,pow_mul,h4,one_pow,mul_one]

private theorem coeff_value (j n : ℕ) (x : ℝ) :
    pick j (unit j ^ n / n.factorial) = (coeff j n).eval x := by
  have he : unit j ^ n / (n.factorial : ℂ) =
      unit j ^ n * (((n.factorial:ℝ)⁻¹ : ℝ) : ℂ) := by simp [div_eq_mul_inv]
  rw [he,pick_mul,coeff,Expr.eval,Expr.eval,div_eq_mul_inv]
  congr 1
  by_cases hj : j = 0
  · simp [unit,hj,pick,Expr.eval]
  · simp only [unit,hj,ite_false,I_pow_mod n]
    have h4 : n % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases h : j = 1 <;> interval_cases hn : n % 4 <;>
      norm_num [digit,h,hn,pick,Expr.eval,pow_succ]

private theorem base_value (j : ℕ) (a : Expr) (x : ℝ) :
    pick j (Complex.exp (unit j * a.eval x)) = (base j a).eval x := by
  by_cases hj : j = 0
  · simp [base,hj,unit,pick,Expr.eval,← Complex.ofReal_exp]
  simp only [unit,hj,ite_false,mul_comm I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  by_cases h : j = 1 <;> simp [base,hj,h,pick,Expr.eval,Expr.cosTerm_eval,-Complex.ofReal_cos,-Complex.ofReal_sin]

private theorem kernel_value (j : ℕ) {a : Expr} {x : ℝ} (h : a.eval x ≠ 0) (n : ℕ) :
    pick j (Complex.exp (unit j * a.eval x) -
      ∑ k ∈ Finset.range n, (unit j * (a.eval x : ℂ)) ^ k / k.factorial) =
      (kernel j a n).eval x * (a.eval x)^n := by
  induction n with
  | zero => simp [kernel,base_value]
  | succ n ih =>
    rw [Finset.sum_range_succ,← sub_sub,pick_sub,ih]
    have he : (unit j * (a.eval x : ℂ)) ^ n / n.factorial =
        unit j ^ n / (n.factorial : ℂ) * (((a.eval x)^n : ℝ) : ℂ) := by
      rw [mul_pow,ofReal_pow]; ring
    rw [he,pick_mul,coeff_value j n x,kernel,Expr.eval,Expr.eval,pow_succ]
    field_simp

theorem kernel_estimate (j n : ℕ) {a : Expr} {x : ℝ}
    (hr : |a.eval x| ≤ 1) (hh : (kernel j a n).Defined x) :
    |(kernel j a n).eval x - (coeff j n).eval 0| ≤ 2 * |a.eval x| := by
  have hn : ‖unit j * a.eval x‖ = |a.eval x| := by unfold unit; split <;> simp
  by_cases hz : a.eval x = 0
  · cases n with
    | succ n => exact (hh.2.2 hz).elim
    | zero =>
      rw [kernel,← base_value,← coeff_value,hz]
      simp
  have hb : ‖unit j * a.eval x‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [hn,div_le_iff₀ (by positivity)]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have ht := Complex.exp_bound' hb
  have hm (z : ℂ) : |pick j z| ≤ ‖z‖ := by
    unfold pick
    split
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  have he := (hm _).trans ht
  rw [hn,kernel_value j hz,kernel,Expr.eval,Expr.eval,(coeff_spec j n).1.constant] at he
  rw [abs_mul,abs_div,abs_pow,pow_succ] at he
  have hf : 1 ≤ ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hle := he.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) hf) (by norm_num))
  have hp : 0 < |a.eval x| := abs_pos.mpr hz
  field_simp at hle
  linarith

theorem kernel_limit (j n : ℕ) {a : Expr}
    (hd : ∀ᶠ x in 𝓝[≠] (0:ℝ), a.Defined x) (hn : a.NonzeroGerm)
    (h : Tendsto a.eval (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (kernel j a n).eval (𝓝[≠] 0) (𝓝 ((coeff j n).eval 0)) := by
  have ht := h.abs
  rw [abs_zero] at ht
  have hs := ht.const_mul 2
  rw [mul_zero] at hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd,hn,ht.eventually_lt_const zero_lt_one,hs.eventually_lt_const hε]
    with x hx hx' hr he
  rw [Real.dist_eq]
  exact (kernel_estimate j n hr.le (kernel_defined j n hx hx')).trans_lt he

end Scalar.Series
