import Scalar.Syntax

/-!
# Elementary expressions with finitely many real variables

Every expression uses finitely many variable indices. A countable
environment lets the same machine handle every finite arity. The
one-variable input language uses variable index zero.
-/

namespace Scalar

inductive MExpr where
  | nat (n : ℕ)
  | var (i : ℕ)
  | add (a b : MExpr)
  | sub (a b : MExpr)
  | mul (a b : MExpr)
  | div (a b : MExpr)
  | sin (a : MExpr)
  | exp (a : MExpr)
  deriving DecidableEq

namespace MExpr
abbrev Point := ℕ → ℝ

def code : MExpr → ℕ
  | nat n => Nat.pair 0 n
  | var i => Nat.pair 1 i
  | add a b => Nat.pair 2 (Nat.pair a.code b.code)
  | sub a b => Nat.pair 3 (Nat.pair a.code b.code)
  | mul a b => Nat.pair 4 (Nat.pair a.code b.code)
  | div a b => Nat.pair 5 (Nat.pair a.code b.code)
  | sin a => Nat.pair 6 a.code
  | exp a => Nat.pair 7 a.code

theorem code_injective : Function.Injective code := by
  intro a
  induction a <;> intro b h <;> cases b <;> simp [code,Nat.pair_eq_pair] at h ⊢
  all_goals grind

noncomputable def eval : MExpr → Point → ℝ
  | nat n, _ => n
  | var i, x => x i
  | add a b, x => a.eval x + b.eval x
  | sub a b, x => a.eval x - b.eval x
  | mul a b, x => a.eval x * b.eval x
  | div a b, x => a.eval x / b.eval x
  | sin a, x => Real.sin (a.eval x)
  | exp a, x => Real.exp (a.eval x)

def Defined : MExpr → Point → Prop
  | nat _, _ | var _, _ => True
  | add a b, x | sub a b, x | mul a b, x => a.Defined x ∧ b.Defined x
  | div a b, x => a.Defined x ∧ b.Defined x ∧ b.eval x ≠ 0
  | sin a, x | exp a, x => a.Defined x

theorem continuousAt {a : MExpr} {x : Point} (h : a.Defined x) : ContinuousAt a.eval x := by
  induction a with
  | nat k => exact continuousAt_const
  | var i => exact (continuous_apply i).continuousAt
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | sub a b ha hb => exact (ha h.1).sub (hb h.2)
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | div a b ha hb => exact (ha h.1).div (hb h.2.1) h.2.2
  | sin a ha => exact Real.continuous_sin.continuousAt.comp (ha h)
  | exp a ha => exact (ha h).rexp

open Filter Topology

theorem regular_near {a : MExpr} {r : Point} (ha : a.Defined r) :
    ∀ᶠ x in 𝓝 r, a.Defined x := by
  induction a with
  | nat | var => exact Eventually.of_forall fun _ => trivial
  | add a b ia ib | sub a b ia ib | mul a b ia ib => exact (ia ha.1).and (ib ha.2)
  | div a b ia ib =>
    exact (ia ha.1).and ((ib ha.2.1).and ((continuousAt ha.2.1).eventually_ne ha.2.2))
  | sin a ia | exp a ia => exact ia ha

end MExpr

namespace Expr

def multi : Expr → MExpr
  | nat n => .nat n
  | var => .var 0
  | add a b => .add a.multi b.multi
  | sub a b => .sub a.multi b.multi
  | mul a b => .mul a.multi b.multi
  | div a b => .div a.multi b.multi
  | sin a => .sin a.multi
  | exp a => .exp a.multi

@[simp] theorem multi_code (a : Expr) : a.multi.code = a.code := by
  induction a <;> simp [multi,MExpr.code,code, *]

@[simp] theorem multi_eval (a : Expr) (x : MExpr.Point) : a.multi.eval x = a.eval (x 0) := by
  induction a <;> simp [multi,MExpr.eval,eval, *]

@[simp] theorem multi_defined (a : Expr) (x : MExpr.Point) :
    a.multi.Defined x ↔ a.Defined (x 0) := by
  induction a <;> simp [multi,MExpr.Defined,Defined, *]

end Expr
end Scalar

namespace Scalar.Germ

open Classical in
/-- A mathematical decoder for the single-variable syntax used in the
effective enumeration of candidates. -/
noncomputable def read (n : ℕ) : Expr :=
  if h : ∃ a : Expr, a.code = n then Classical.choose h else .var

@[simp] theorem read_code (a : Expr) : read a.code = a := by
  have h : ∃ b : Expr, b.code = a.code := ⟨a,rfl⟩
  unfold read
  rw [dite_eq_left h]
  exact Expr.code_injective (Classical.choose_spec h)

end Scalar.Germ
