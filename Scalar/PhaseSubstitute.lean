import Scalar.PhaseInterface
import Scalar.RecurrenceCover
import Scalar.ChartFactors
import Scalar.PhaseGeneric

/-! Regularity and tameness under changes of angle coordinates. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology

variable {s r : System} {w z : List ℝ} {a b : MExpr}

def sub (f : ℕ → MExpr) : MExpr → MExpr
  | .var i => f i
  | .nat n => .nat n
  | .add a b => .add (sub f a) (sub f b)
  | .sub a b => .sub (sub f a) (sub f b)
  | .mul a b => .mul (sub f a) (sub f b)
  | .div a b => .div (sub f a) (sub f b)
  | .exp a => .exp (sub f a)
  | .sin a => .sin (sub f a)

theorem sub_eval {x y : MExpr.Point} {f : ℕ → MExpr}
    (he : ∀ i, (f i).eval x = y i) (a : MExpr) :
    (sub f a).eval x = a.eval y := by
  induction a <;> simp only [sub,MExpr.eval, *]

theorem sub_defined {x y : MExpr.Point} {f : ℕ → MExpr}
    (he : ∀ i, (f i).eval x = y i) (hd : ∀ i, (f i).Defined x) (a : MExpr) :
    (sub f a).Defined x ↔ a.Defined y := by
  induction a <;> simp only [sub,MExpr.Defined,sub_eval he, *]

theorem sub_den (f : ℕ → MExpr) (a b : MExpr) (hb : b ∈ denoms (sub f a)) :
    (∃ c ∈ denoms a, b = sub f c) ∨ ∃ i, b ∈ denoms (f i) := by
  induction a with
  | nat => simp [sub,denoms] at hb
  | var i => exact Or.inr ⟨i,hb⟩
  | exp _ ih | sin _ ih => exact ih hb
  | add _ _ | sub _ _ | mul _ _ | div _ _ =>
    simp only [denoms,sub,List.mem_cons,List.mem_append] at hb ⊢
    grind

theorem sub_tame {f : ℕ → MExpr} (ht : ∀ i, ∀ a ∈ denoms (f i), TermTame a z)
    (_h : TameExpr a w) (hk : ∀ b ∈ a :: denoms a, TermTame (sub f b) z) :
    TameExpr (sub f a) z := by
  refine TameExpr.of_val_den (hk a List.mem_cons_self) ?_
  intro b hb
  rcases sub_den f a b hb with ⟨c,hc,rfl⟩|⟨i,hi⟩
  · exact hk c (List.mem_cons_of_mem _ hc)
  · exact ht i b hi

def Map.entry (M : Map s w r z) : ℕ → MExpr
  | 0 => .var 0
  | i+1 => if h : i < w.length then
      .mul (.nat (M.degree ⟨i,h⟩)) (.var ((M.index ⟨i,h⟩).val+1)) else .nat 0

theorem Map.eval (M : Map s w r z) (p : Point z.length) (i : ℕ) :
    (M.entry i).eval (env p) = env (M.pull p) i := by
  cases i with
  | zero => rfl
  | succ i => by_cases h : i < w.length <;> simp [entry,MExpr.eval,env,pull,h]

def Map.on (M : Map s w r z) := sub M.entry

theorem Map.value (M : Map s w r z) (a : MExpr) (p : Point z.length) :
    Insertion.value (M.on a) p = Insertion.value a (M.pull p) :=
  sub_eval (M.eval p) a

theorem Map.nice (M : Map s w r z) (ha : Nice w a) : Nice z (M.on a) := by
  constructor
  · apply sub_tame (f := M.entry) _ ha.1
    · intro b hb
      obtain ⟨k,hk⟩ := ha.1 b hb
      exact ⟨k,(M.tame hk).congr (Eventually.of_forall fun p => (M.value b p).symm)⟩
    · intro i
      cases i with
      | zero => simp [entry,denoms]
      | succ i => by_cases h : i < w.length <;> simp [entry,h,denoms]
  · filter_upwards [M.tends.eventually ha.2] with p hp
    apply (sub_defined (M.eval p) _ a).mpr hp
    intro i
    cases i with
    | zero => trivial
    | succ i => by_cases h : i < w.length <;> simp [entry,h,MExpr.Defined]

theorem Nice.near (ha : Nice w a) :
    ∀ᶠ c in 𝓝 w.get, (∀ b ∈ a :: denoms a, ∃ h, Tame c h (value b)) ∧
      ∀ᶠ p in tube c, a.Defined (env p) := by
  refine Eventually.and ?_ (move_center ha.2)
  apply (a :: denoms a).finite_toSet.eventually_all.mpr
  intro b hb
  obtain ⟨h,hh⟩ := ha.1 b hb
  exact hh.near.mono fun _ h' => ⟨h,h'⟩

end Scalar.Tail.Insertion
