import Scalar.PhaseInterface
import Scalar.Recurrence
import Scalar.Sign

/-! # Representatives of expressions on a triangular phase system -/

namespace Scalar.Tail.Insertion

open Asymptotic Real Filter

/-- Each entry is an angle index followed by the positive and negative
parts of an integer coefficient. Repeated indices are allowed. -/
abbrev Word := List (ℕ × ℕ × ℕ)

def angle (i : ℕ) := MExpr.var (i+1)

def linear (f : ℕ → MExpr) : Word → MExpr
  | [] => .nat 0
  | (i,m,n) :: l => .add (.mul (.sub (.nat m) (.nat n)) (f i)) (linear f l)

def wave (s : System) (l : Word) (a : MExpr) : MExpr :=
  .sin (.add (.sub a (linear (node s) l)) (linear angle l))

inductive Rep (s : System) : Expr → MExpr → Prop
  | nat (n : ℕ) : Rep s (.nat n) (.nat n)
  | var : Rep s .var (.var 0)
  | add {a b x y} : Rep s a x → Rep s b y → Rep s (.add a b) (.add x y)
  | sub {a b x y} : Rep s a x → Rep s b y → Rep s (.sub a b) (.sub x y)
  | mul {a b x y} : Rep s a x → Rep s b y → Rep s (.mul a b) (.mul x y)
  | div {a b x y} : Rep s a x → Rep s b y → Rep s (.div a b) (.div x y)
  | exp {a x} : Rep s a x → Rep s (.exp a) (.exp x)
  | sin {a x} (l : Word) : Rep s a x → Rep s (.sin a) (wave s l x)

variable {s : System} {t : ℝ} {w : List ℝ} {a : Expr} {x : MExpr}

private theorem rel_append {α β : Type} {R : α → β → Prop}
    {x y : List α} {u v : List β} (h : List.Forall₂ R x u) (k : List.Forall₂ R y v) :
    List.Forall₂ R (x++y) (u++v) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem orbit_length (h : Orbit s t w) : w.length = dim s := by
  induction s generalizing w with
  | nil => rw [Orbit] at h; simp [h,dim]
  | cons g s ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := h
    simp [dim,ih hu,← hv.length_eq]

theorem orbit_phases (h : Orbit s t w) (z : List ℝ) :
    List.Forall₂ (fun b x => ∃ m : ℤ, x = b.eval (point t (w++z)) - 2*π*m) (phases s) w := by
  induction s generalizing w z with
  | nil =>
    rw [Orbit] at h
    rw [h]
    exact .nil
  | cons g s ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := h
    rw [phases,List.append_assoc]
    apply rel_append (ih hu (v++z))
    rw [List.forall₂_iff_get]
    refine ⟨by rw [List.length_map,hv.length_eq],fun i hi hj => ?_⟩
    have hh := (List.forall₂_iff_get.mp hv).2 i (by simpa using hi) hj
    simpa [truncate_eval (orbit_length hu)] using hh.2

theorem orbit_angle (h : Orbit s t w) (i : ℕ) :
    ∃ m : ℤ, (angle i).eval (point t w) = (node s i).eval (point t w) - 2*π*m := by
  have he := (phases_length s).trans (orbit_length h).symm
  by_cases hi : i < w.length
  · have hj : i < (phases s).length := by omega
    simpa [angle,node,MExpr.eval,point,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using
        (List.forall₂_iff_get.mp (orbit_phases h [])).2 i hj hi
  · refine ⟨0,?_⟩
    simp [angle,node,MExpr.eval,point,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (not_lt.mp hi),List.getElem?_eq_none (show (phases s).length ≤ i by omega)]

theorem orbit_linear (h : Orbit s t w) (l : Word) :
    ∃ m : ℤ, (linear angle l).eval (point t w) =
      (linear (node s) l).eval (point t w) - m * (2*π) := by
  induction l with
  | nil => exact ⟨0,by simp [linear]⟩
  | cons r l ih =>
    rcases r with ⟨i,m,n⟩
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,hj⟩ := orbit_angle h i
    refine ⟨((m:ℤ)-n)*j+k,?_⟩
    simp only [linear,MExpr.eval,hk,hj]
    push_cast
    ring

theorem Rep.agree (hr : Rep s a x) (h : Orbit s t w) :
    x.eval (point t w) = a.eval t := by
  induction hr with
  | sin l _ ih =>
    obtain ⟨m,hm⟩ := orbit_linear h l
    simp only [wave,MExpr.eval,Expr.eval,hm,ih]
    rw [show ∀ y z c : ℝ, y-z+(z-c) = y-c by intros; ring, sin_sub_int_mul_two_pi]
  | nat | var => rfl
  | _ => simp only [MExpr.eval,Expr.eval, *]

end Scalar.Tail.Insertion
