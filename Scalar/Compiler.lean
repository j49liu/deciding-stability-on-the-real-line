import Scalar.Syntax
import Scalar.Flat

/-! Computable substitution into finite formula templates. -/
namespace Scalar
open scoped ContDiff
namespace Described
variable {F G : ℕ → ℝ → ℝ}

private theorem pair {a b : ℕ → ℕ} (ha : Computable a) (hb : Computable b) :
    Computable (fun e => Nat.pair (a e) (b e)) :=
  Primrec₂.natPair.to_comp.comp ha hb

theorem nat (k : ℕ) : Described (fun _ _ => (k : ℝ)) :=
  ⟨fun _ => .nat k, .const _, fun _ _ _ => ⟨trivial, rfl⟩⟩

theorem param : Described (fun e _ => (e : ℝ)) :=
  ⟨fun e => .nat e, pair (.const 0) .id, fun _ _ _ => ⟨trivial, rfl⟩⟩

theorem var : Described (fun _ x => x) :=
  ⟨fun _ => .var, .const _, fun _ _ _ => ⟨trivial, rfl⟩⟩

theorem add (hf : Described F) (hg : Described G) :
    Described (fun e x => F e x + G e x) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hk⟩ := hg
  refine ⟨fun e => .add (a e) (b e), pair (.const 2) (pair ha hb), fun e x hx => ?_⟩
  obtain ⟨ua, va⟩ := he e x hx
  obtain ⟨ub, vb⟩ := hk e x hx
  simp [Expr.Defined, Expr.eval, ua, va, ub, vb]

theorem sub (hf : Described F) (hg : Described G) :
    Described (fun e x => F e x - G e x) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hk⟩ := hg
  refine ⟨fun e => .sub (a e) (b e), pair (.const 3) (pair ha hb), fun e x hx => ?_⟩
  obtain ⟨ua, va⟩ := he e x hx
  obtain ⟨ub, vb⟩ := hk e x hx
  simp [Expr.Defined, Expr.eval, ua, va, ub, vb]

theorem mul (hf : Described F) (hg : Described G) :
    Described (fun e x => F e x * G e x) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hk⟩ := hg
  refine ⟨fun e => .mul (a e) (b e), pair (.const 4) (pair ha hb), fun e x hx => ?_⟩
  obtain ⟨ua, va⟩ := he e x hx
  obtain ⟨ub, vb⟩ := hk e x hx
  simp [Expr.Defined, Expr.eval, ua, va, ub, vb]

theorem div (hf : Described F) (hg : Described G) (hne : ∀ e x, x ≠ 0 → G e x ≠ 0) :
    Described (fun e x => F e x / G e x) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hk⟩ := hg
  refine ⟨fun e => .div (a e) (b e), pair (.const 5) (pair ha hb), fun e x hx => ?_⟩
  obtain ⟨ua, va⟩ := he e x hx
  obtain ⟨ub, vb⟩ := hk e x hx
  simp [Expr.Defined, Expr.eval, ua, va, ub, vb, hne e x hx]

theorem sin (hf : Described F) : Described (fun e x => Real.sin (F e x)) := by
  obtain ⟨a, ha, he⟩ := hf
  refine ⟨fun e => .sin (a e), pair (.const 6) ha, fun e x hx => ?_⟩
  obtain ⟨u, v⟩ := he e x hx
  simp [Expr.Defined, Expr.eval, u, v]

theorem exp (hf : Described F) : Described (fun e x => Real.exp (F e x)) := by
  obtain ⟨a, ha, he⟩ := hf
  refine ⟨fun e => .exp (a e), pair (.const 7) ha, fun e x hx => ?_⟩
  obtain ⟨u, v⟩ := he e x hx
  simp [Expr.Defined, Expr.eval, u, v]

theorem one : Described (fun _ _ => 1) := by simpa using nat 1
theorem zero : Described (fun _ _ => 0) := by simpa using nat 0
theorem neg (hf : Described F) : Described (fun e x => - F e x) := by
  simpa using zero.sub hf

theorem pow (hf : Described F) (n : ℕ) : Described (fun e x => F e x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem inv (hf : Described F) (hne : ∀ e x, x ≠ 0 → F e x ≠ 0) :
    Described (fun e x => (F e x)⁻¹) := by simpa using one.div hf hne

theorem int (k : ℤ) : Described (fun _ _ => (k : ℝ)) := by
  cases k with
  | ofNat n => exact_mod_cast nat n
  | negSucc n => simpa using (nat (n+1)).neg

theorem subst {ι : Type} {Q : ℕ → (ι → ℝ) → ℝ} (h : SineRing Q)
    {u : ι → ℕ → ℝ → ℝ} (hu : ∀ i, Described (u i)) :
    Described (fun e x => Q e (fun i => u i e x)) := by
  induction h with
  | const k => exact int k
  | param => exact param
  | coord i => exact hu i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact ih.sin

theorem damped (hf : Described F) : Described (fun e => damp (F e)) := by
  obtain ⟨a, ha, he⟩ := hf.mul (((var.pow 4).inv (by
    intro e x hx; exact pow_ne_zero _ hx)).neg.exp)
  exact ⟨a, ha, fun e x hx => by dsimp only; rw [damp_eq _ hx]; exact he e x hx⟩


theorem to_inputs (hf : Described F) (h0 : ∀ e, F e 0 = 0)
    (hs : ∀ e, ContDiff ℝ ∞ (F e)) :
    ∃ a : ℕ → Expr, Computable (fun e => (a e).code) ∧
      ∀ e, (a e).Valid ∧ (a e).field = F e := by
  obtain ⟨a, ha, he⟩ := hf
  refine ⟨a, ha, fun e => ?_⟩
  have h : (a e).field = F e := by
    funext x
    by_cases hx : x = 0
    · simp [hx, h0]
    · simpa [Expr.field, hx] using (he e x hx).2
  exact ⟨⟨fun x hx => (he e x hx).1, h.symm ▸ hs e⟩, h⟩

end Described

/-- Restricting a promise algorithm to any uniformly coded valid family gives
a total computable predicate on its parameter. -/
theorem Solves.pullback {D P : Expr → Prop} (h : Solves D P) {a : ℕ → Expr}
    (ha : Computable (fun e => (a e).code)) (hd : ∀ e, D (a e)) :
    ComputablePred fun e => P (a e) := by
  obtain ⟨c, hc⟩ := h
  choose b hb hr using fun e => hc (a e) (hd e)
  have hcomp : Computable b :=
    (Nat.Partrec.Code.eval_part.comp (.const c) ha).of_eq_tot hb
  have hq : ComputablePred (fun e => b e = 1) := by
    exact ⟨inferInstance, (Primrec.eq.decide.to_comp.comp hcomp (.const 1))⟩
  exact hq.of_eq hr

end Scalar
