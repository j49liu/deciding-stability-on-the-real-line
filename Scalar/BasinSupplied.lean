import Scalar.BasinFinite
import Scalar.RecurrenceSearch

/-!
# Basin algorithms with a supplied rational inner radius

The radius is part of each input. A single enumeration works without an
exact zero test. The procedure for a finite endpoint uses the compact test.
-/

namespace Scalar.InnerRadius

open Numeric Set Endpoint
open scoped ContDiff

theorem las {a : Expr} {r : ℝ} (h : InnerRadius a r) (ha : a.Valid) : LAS a.field := by
  have hf := (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have hi : ∀ x : ℝ, |x| < r → x ∈ Basin a.field :=
    fun _ hx => h.2 (abs_lt.mp hx)
  exact ⟨ls_of_basin_nhds hf a.field_zero h.1 hi, r, h.1, hi⟩

/-- Enumerate the nonempty rational open intervals with both endpoints in the basin. -/
theorem enumeration :
    ∃ p : (ℕ × QCode × QCode × QCode) → Prop, REPred p ∧
      ∀ a : Expr, a.Valid → ∀ r : QCode, InnerRadius a (val r) → ∀ x : ℝ,
        (x ∈ Basin a.field ↔ ∃ l u, p (a.code,r,l,u) ∧ x ∈ Ioo (val l) (val u)) := by
  obtain ⟨p,hp,he⟩ := membership_re
  let T := ℕ × QCode × QCode × QCode
  have ha : Primrec (fun t : T => t.1) := .fst
  have hr : Primrec (fun t : T => t.2.1) := Primrec.fst.comp .snd
  have hl : Primrec (fun t : T => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hu : Primrec (fun t : T => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have h := Tail.Search.both (ltQ_pr.comp hl hu).computablePred.to_re
    (Tail.Search.both (Tail.Search.pre hp (ha.pair (hr.pair hl)))
      (Tail.Search.pre hp (ha.pair (hr.pair hu))))
  refine ⟨_,h,fun a hv r hi x => ?_⟩
  rw [BasinEnumeration.intervals hv (hi.las hv)]
  simp only [he a hv r hi,ltQ_iff]
  constructor
  · rintro ⟨l,u,hb,hx⟩
    exact ⟨l,u,⟨hx.1.trans hx.2,hb⟩,hx⟩
  · rintro ⟨l,u,⟨_,hb⟩,hx⟩
    exact ⟨l,u,hb,hx⟩

private abbrev GridInput := ℕ × QCode × ℕ × ℕ

private def gridQuery (t : GridInput) (n : ℕ) : Input :=
  let q := (n+1,0,2^t.2.2.2-1)
  (t.1,t.2.1,if t.2.2.1 = 0 then q else negQ q)

private theorem gridQuery_pr : Primrec₂ gridQuery := by
  have n : Primrec (fun t : GridInput × ℕ => t.2) := .snd
  have r : Primrec (fun t : GridInput × ℕ => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have dp : Primrec (fun t : GridInput × ℕ => t.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
  have q := (Primrec.succ.comp n).pair ((Primrec.const 0).pair
    (Primrec.nat_sub.comp (pow_two_primrec.comp (Primrec.snd.comp dp)) (.const 1)))
  exact ((Primrec.fst.comp .fst).pair (r.pair
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp dp) (.const 0)) q (negQ_pr.comp q)))).to₂

private theorem gridQuery_val (t : GridInput) (n : ℕ) :
    val (gridQuery t n).2.2 = sidePoint t.2.2.1 (dyadic n t.2.2.2) := by
  have h : val (n+1,0,2^t.2.2.2-1) = dyadic n t.2.2.2 := by
    rw [val]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero]
    exact dyadic_eq _ _
  simp only [gridQuery,sidePoint]
  split <;> simp [h]

/-- Scan a dyadic grid on the requested side until the first point outside
the basin. The opposite endpoint may be infinite. -/
theorem endpoints (hc : CompactTests) :
    ∃ c : (ℕ × QCode × ℕ × ℕ) →. ℕ, Partrec c ∧
      ∀ a : Expr, a.Valid → ∀ r : QCode, InnerRadius a (val r) →
        ∀ d : ℕ, FiniteSide a d → ∀ p,
          ∃ n ∈ c (a.code,r,d,p), |dyadic n p - sideRadius a.field d| ≤ 1 / 2^p := by
  obtain ⟨c,hc,he⟩ := membership hc
  let step (t : GridInput) (n : ℕ) := (c (gridQuery t n)).map (fun y => decide (y ≠ 1))
  have hr : Partrec₂ step := by
    have hf : Primrec (fun y : ℕ => decide (y ≠ 1)) :=
      (Primrec.eq.comp .id (.const 1)).not.decide
    exact ((hc.comp (Primrec.to_comp gridQuery_pr)).map (hf.comp .snd).to₂.to_comp).to₂
  refine ⟨_,Partrec.rfind hr,fun a ha r hi d h p => ?_⟩
  obtain ⟨hpos,hs⟩ := h.spec ha (hi.las ha)
  let t := (a.code,r,d,p)
  have hg (n : ℕ) : step t n = Part.some (decide (¬dyadic n p < sideRadius a.field d)) := by
    obtain ⟨y,hy,hv⟩ := he a ha r hi (gridQuery t n).2.2
    change y ∈ c (gridQuery t n) at hy
    rw [gridQuery_val,hs _ (by unfold dyadic; positivity)] at hv
    simp only [step,Part.eq_some_iff.mpr hy,Part.map_some]
    simp [hv,t]
  obtain ⟨n,hn,hm,he⟩ := exists_least_grid hpos p
  refine ⟨n,Nat.mem_rfind.mpr ⟨?_,?_⟩,he⟩
  · rw [hg n]
    simp [hn]
  · intro m hmn
    rw [hg m]
    simp [hm m hmn]

end Scalar.InnerRadius
