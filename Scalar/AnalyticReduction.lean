import Scalar.AnalyticBasic
import Scalar.AnalyticCode

/-!
# Reductions from closed-term zero recognition

This file proves the lower bounds in Proposition 4.5 for isolation,
Lyapunov stability and local asymptotic stability using actual codes
of partial recursive decision procedures.
-/

namespace Scalar
open Nat Set

/-- Precompose a decision procedure by a total, primitive recursive
transformation of expression codes. -/
theorem Solves.precompose {D P D' P' : Expr → Prop} (h : Solves D P)
    (F : Expr → Expr) (g : ℕ → ℕ) (hg : Primrec g) (hc : ∀ a, g a.code = (F a).code)
    (hd : ∀ a, D' a → D (F a)) (he : ∀ a, D' a → (P (F a) ↔ P' a)) :
    Solves D' P' := by
  obtain ⟨c, hc'⟩ := h
  have hm := Nat.Partrec.Code.eval_part.comp (.const c) hg.to_comp
  obtain ⟨d,hd'⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hm)
  refine ⟨d,fun a ha ↦ ?_⟩
  obtain ⟨b,hb,hp⟩ := hc' _ (hd a ha)
  refine ⟨b,?_,hp.trans (he a ha)⟩
  rw [hd']
  change b ∈ c.eval (g a.code)
  rwa [hc]

theorem Solves.negate {D P : Expr → Prop} (h : Solves D P) :
    Solves D (fun a ↦ ¬P a) := by
  obtain ⟨c, hc⟩ := h
  let flip (b : ℕ) := if b = 1 then 0 else 1
  have hf : Primrec flip := Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const _) (.const _)
  have hm := (Nat.Partrec.Code.eval_part.comp (.const c) (Computable.id (α := ℕ))).map
    ((hf.comp Primrec.snd).to₂.to_comp)
  obtain ⟨d,hd⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hm)
  refine ⟨d, fun a ha ↦ ?_⟩
  obtain ⟨b,hb,hp⟩ := hc a ha
  refine ⟨flip b,?_,by simp [flip, hp]⟩
  rw [hd]
  exact (Part.mem_map_iff _).mpr ⟨b,hb,rfl⟩

namespace AnalyticReduction

def freeze (a : Expr) := a.substitute (.nat 0)

theorem freeze_defined {a : Expr} (ha : a.Defined 0) (x : ℝ) : (freeze a).Defined x :=
  Expr.defined_substitute (b := .nat 0) (by trivial) (by simpa [Expr.eval] using ha)

@[simp] theorem freeze_eval (a : Expr) (x : ℝ) : (freeze a).eval x = a.eval 0 := by
  simp [freeze, Expr.eval_substitute, Expr.eval]

def lin (a : Expr) := Expr.mul (freeze a) .var

def cub (a : Expr) :=
  Expr.mul .var (.sub (.mul (freeze a) (freeze a)) (.mul .var .var))

private def square (a : Expr) := Expr.mul a a

def radial (a : Expr) :=
  Expr.mul (.mul (.sub (.nat 0) .var)
    (square (.sub (square (freeze a)) (square .var))))
    (square (.sub (.nat 1) (square .var)))

/-- Convenient constructors for finite expression transformations. -/
def CanBuild (F : Expr → Expr) : Prop :=
  ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, g a.code = (F a).code

namespace CanBuild
variable {F G : Expr → Expr}

theorem const (a : Expr) : CanBuild (fun _ ↦ a) := ⟨_,.const a.code, fun _ ↦ rfl⟩

theorem frozen : CanBuild freeze :=
  ⟨_,Expr.substituteCode_primrec (.nat 0), Expr.substituteCode_spec (.nat 0)⟩

theorem mul (hf : CanBuild F) (hg : CanBuild G) : CanBuild (fun a ↦ .mul (F a) (G a)) := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  exact ⟨_, Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp hf hg),
    fun a ↦ by simp [hf', hg', Expr.code]⟩

theorem sub (hf : CanBuild F) (hg : CanBuild G) : CanBuild (fun a ↦ .sub (F a) (G a)) := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  exact ⟨_, Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp hf hg),
    fun a ↦ by simp [hf', hg', Expr.code]⟩

theorem sq (hf : CanBuild F) : CanBuild (fun a ↦ square (F a)) := hf.mul hf

theorem lin_code : CanBuild lin := frozen.mul (const .var)

theorem cub_code : CanBuild cub := (const .var).mul (frozen.sq.sub (const .var).sq)

theorem radial_code : CanBuild radial :=
  (((const (.nat 0)).sub (const .var)).mul (frozen.sq.sub (const .var).sq).sq).mul
    (((const (.nat 1)).sub (const .var).sq).sq)

end CanBuild

theorem input_of_defined {a : Expr} (hd : ∀ x, a.Defined x) (h0 : a.eval 0 = 0) :
    a.AnalyticInput := by
  have he : a.field = a.eval := by
    ext x
    by_cases hx : x = 0 <;> simp [Expr.field, hx, h0]
  refine ⟨fun x _ ↦ hd x, ?_⟩
  rw [he]
  exact Expr.analyticAt_eval (hd _)

variable {a : Expr}

theorem lin_input (ha : a.Defined 0) : (lin a).AnalyticInput :=
  input_of_defined (fun x ↦ ⟨freeze_defined ha x, trivial⟩) (by simp [lin, Expr.eval])

theorem cub_input (ha : a.Defined 0) : (cub a).AnalyticInput :=
  input_of_defined (fun x ↦ by simp [cub, Expr.Defined, freeze_defined ha]) (by simp [cub, Expr.eval])

theorem radial_input (ha : a.Defined 0) : (radial a).AnalyticInput :=
  input_of_defined (fun x ↦ by simp [radial, square, Expr.Defined, freeze_defined ha])
    (by simp [radial, square, Expr.eval])

theorem lin_eval (a : Expr) (x : ℝ) : (lin a).field x = a.eval 0 * x := by
  by_cases hx : x = 0 <;> simp [lin, Expr.field, hx, Expr.eval]

theorem cub_eval (a : Expr) (x : ℝ) : (cub a).field x = x * (a.eval 0 ^ 2 - x ^ 2) := by
  by_cases hx : x = 0 <;> simp [cub, Expr.field, hx, Expr.eval, sq]

theorem radial_eval (a : Expr) (x : ℝ) :
    (radial a).field x = -x * (a.eval 0 ^ 2 - x ^ 2) ^ 2 * (1 - x ^ 2) ^ 2 := by
  by_cases hx : x = 0 <;> simp [radial, square, Expr.field, hx, Expr.eval, sq]

theorem lin_isolated : Isolated (lin a).field ↔ a.eval 0 ≠ 0 := by
  constructor
  · rintro ⟨r,hr,h⟩ hz
    obtain ⟨x,hx,hxr⟩ := exists_between hr
    exact h x hx.ne' (by rwa [abs_of_pos hx]) (by simp [lin_eval, hz])
  · exact fun hn ↦ ⟨1, zero_lt_one, fun x hx _ ↦ by rw [lin_eval]; exact mul_ne_zero hn hx⟩

theorem cub_isolated : Isolated (cub a).field := by
  by_cases h : a.eval 0 = 0
  · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    simp [cub_eval, h, hx]
  · refine ⟨|a.eval 0|,abs_pos.mpr h, fun x hx hxr ↦ ?_⟩
    rw [cub_eval]
    exact mul_ne_zero hx (sub_pos.mpr (sq_lt_sq.mpr hxr)).ne'

theorem cub_las (ha : a.Defined 0) : LAS (cub a).field ↔ a.eval 0 = 0 := by
  rw [las_iff (cub_input ha).lipschitz (Expr.field_zero _)]
  constructor
  · rintro ⟨r,hr,h⟩
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr (abs_pos.mpr hn))
    obtain ⟨hxr,hxc⟩ := lt_min_iff.mp hx'
    have hneg := h x hx.ne' (by rwa [abs_of_pos hx])
    rw [cub_eval] at hneg
    have hpos : 0 < a.eval 0 ^ 2 - x ^ 2 :=
      sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hx]))
    exact hneg.not_ge (mul_pos hx (mul_pos hx hpos)).le
  · intro hz
    refine ⟨1,zero_lt_one,fun x hx _ ↦ ?_⟩
    rw [cub_eval, hz, ← mul_assoc, ← sq, zero_pow (by decide), zero_sub]
    exact mul_neg_of_pos_of_neg (sq_pos_iff.mpr hx) (neg_neg_of_pos (sq_pos_iff.mpr hx))

theorem cub_ls (ha : a.Defined 0) : LS (cub a).field ↔ a.eval 0 = 0 :=
  (ls_iff_las_of_isolated (cub_input ha).lipschitz (Expr.field_zero _) cub_isolated).trans
    (cub_las ha)

/-- Additional promise of isolation can be preserved in the reduction
from zero recognition to either stability problem. -/
def isolatedAnalytic (a : Expr) : Prop := a.AnalyticInput ∧ Isolated a.field

theorem isolation_implies_zero (h : Solves Expr.AnalyticInput (fun a ↦ Isolated a.field)) :
    ZeroTest := by
  obtain ⟨g,hg,hc⟩ := CanBuild.lin_code
  exact h.negate.precompose lin g hg hc (fun _ ha ↦ lin_input ha)
    (fun _ _ ↦ by simp [lin_isolated])

theorem ls_implies_zero {D : Expr → Prop} (h : Solves D (fun a ↦ LS a.field))
    (hp : ∀ a, isolatedAnalytic a → D a) : ZeroTest := by
  obtain ⟨g,hg,hc⟩ := CanBuild.cub_code
  exact h.precompose cub g hg hc (fun _ ha ↦ hp _ ⟨cub_input ha,cub_isolated⟩)
    (fun _ ha ↦ cub_ls ha)

theorem las_implies_zero {D : Expr → Prop} (h : Solves D (fun a ↦ LAS a.field))
    (hp : ∀ a, isolatedAnalytic a → D a) : ZeroTest := by
  obtain ⟨g,hg,hc⟩ := CanBuild.cub_code
  exact h.precompose cub g hg hc (fun _ ha ↦ hp _ ⟨cub_input ha,cub_isolated⟩)
    (fun _ ha ↦ cub_las ha)

theorem radial_las (ha : a.Defined 0) : LAS (radial a).field := by
  apply (las_iff (radial_input ha).lipschitz (Expr.field_zero _)).mpr
  have h : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ x : ℝ, x ≠ 0 → |x| < r → a.eval 0 ^ 2 - x ^ 2 ≠ 0 := by
    by_cases hc : a.eval 0 = 0
    · exact ⟨1, zero_lt_one, le_rfl, fun x hx _ ↦ by simp [hc,hx]⟩
    · exact ⟨min 1 |a.eval 0|, lt_min zero_lt_one (abs_pos.mpr hc), min_le_left _ _,
        fun x _ hx ↦ (sub_pos.mpr (sq_lt_sq.mpr (lt_min_iff.mp hx).2)).ne'⟩
  obtain ⟨r,hr,hr',hne⟩ := h
  refine ⟨r,hr,fun x hx hxr ↦ ?_⟩
  have hx' : 1 - x ^ 2 ≠ 0 := by
    have hlt : x ^ 2 < (1 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_one]; exact hxr.trans_le hr')
    exact (sub_pos.mpr (by simpa using hlt)).ne'
  rw [radial_eval, ← mul_assoc, ← mul_assoc, mul_neg, ← sq]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_iff.mpr hx))
    (sq_pos_iff.mpr (hne x hx hxr))) (sq_pos_iff.mpr hx')

theorem radial_bounded (ha : a.Defined 0) :
    Bornology.IsBounded (Basin (radial a).field) := by
  have hL := (radial_input ha).lipschitz
  apply (Metric.isBounded_Ioo (-1 : ℝ) 1).subset
  intro x hx
  constructor
  · by_contra! h
    have hneg : x < 0 := by linarith
    have hpos := (mem_basin_iff_neg hL (Expr.field_zero _) hneg).mp hx (-1) h (by norm_num)
    norm_num [radial_eval] at hpos
  · by_contra! h
    have hpos : 0 < x := by linarith
    have hneg := (mem_basin_iff_pos hL (Expr.field_zero _) hpos).mp hx 1 zero_lt_one h
    norm_num [radial_eval] at hneg

def analyticBoundedSink (a : Expr) : Prop :=
  a.AnalyticInput ∧ LAS a.field ∧ Bornology.IsBounded (Basin a.field)

theorem radial_sink (ha : a.Defined 0) : analyticBoundedSink (radial a) :=
  ⟨radial_input ha,radial_las ha,radial_bounded ha⟩

/-- A positive isolation radius for the promised family separates a nonzero
constant from zero. The same applies to every inner basin radius. -/
theorem radial_gap (ha : a.Defined 0) {r : ℝ}
    (h : (∀ x, x ≠ 0 → |x| < r → (radial a).field x ≠ 0) ∨
      Ioo (-r) r ⊆ Basin (radial a).field) (hn : a.eval 0 ≠ 0) :
    r ≤ |a.eval 0| := by
  by_contra! hlt
  have hz : (radial a).field (a.eval 0) = 0 := by simp [radial_eval]
  rcases h with hi | hb
  · exact hi _ hn hlt hz
  · have hsgn := sign_of_mem_basin (radial_input ha).lipschitz (Expr.field_zero _)
      (hb (abs_lt.mp hlt)) hn
    simp [hz] at hsgn

end AnalyticReduction
end Scalar
