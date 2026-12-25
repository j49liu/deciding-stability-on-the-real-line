import Scalar.CompactDecision
import Scalar.BasinDegree

/-!
# Rational membership given one inner radius

A single strict sign test on a compact interval decides membership. Its
accepting cases can be enumerated using only rational enclosures.
-/

namespace Scalar

open Set Numeric
open scoped ContDiff

def InnerRadius (a : Expr) (r : ℝ) : Prop := 0 < r ∧ Ioo (-r) r ⊆ Basin a.field

def InnerRoutine (D : Expr → Prop) := RationalProcedure D InnerRadius

def MembershipRoutine (D : Expr → Prop) : Prop :=
  ∃ c : (ℕ × QCode) →. ℕ, Partrec c ∧ ∀ a : Expr, D a → ∀ q : QCode,
    ∃ y ∈ c (a.code,q), (y = 1 ↔ val q ∈ Basin a.field)

namespace InnerRadius

abbrev Input := ℕ × QCode × QCode
abbrev Query := ℕ × ℕ × QCode × QCode

def test (p : Input) : Query :=
  let r := mulQ p.2.1 (1,0,1)
  if ltQ p.2.2 (natQ 0) then (p.1,1,p.2.2,negQ r) else (p.1,2,r,p.2.2)

theorem test_pr : Primrec test := by
  have a : Primrec (fun p : Input => p.1) := .fst
  have q : Primrec (fun p : Input => p.2.2) := Primrec.snd.comp .snd
  have r : Primrec (fun p : Input => mulQ p.2.1 (1,0,1)) :=
    mulQ_pr.comp (Primrec.fst.comp .snd) (.const _)
  exact Primrec.ite (ltQ_pr.comp q (.const (natQ 0)))
    (a.pair ((Primrec.const 1).pair (q.pair (negQ_pr.comp r))))
    (a.pair ((Primrec.const 2).pair (r.pair q)))

variable {a : Expr} {r : QCode}

theorem half (h : InnerRadius a (val r)) :
    let b := val (mulQ r (1,0,1))
    0 < b ∧ b ∈ Basin a.field ∧ -b ∈ Basin a.field := by
  have ht : val (1,0,1) = 1 / 2 := by norm_num [val]
  simp only [mul_val,ht]
  have hp := h.1
  exact ⟨by positivity,h.2 ⟨by linarith,by linarith⟩,h.2 ⟨by linarith,by linarith⟩⟩

theorem characterize (h : InnerRadius a (val r)) (ha : a.Valid) (q : QCode) :
    ∃ (k : ℕ) (l u : QCode), test (a.code,r,q) = (a.code,k,l,u) ∧
      (∀ x ∈ Icc (val l) (val u), a.Defined x) ∧
      ((∀ x ∈ Icc (val l) (val u), if k = 0 then a.eval x ≠ 0
      else if k = 1 then 0 < a.eval x else a.eval x < 0) ↔ val q ∈ Basin a.field) := by
  have hf := (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  let b := mulQ r (1,0,1)
  obtain ⟨hb,hr,hl⟩ := h.half
  have hq : ltQ q (natQ 0) ↔ val q < 0 := by simp [ltQ_iff]
  by_cases hn : val q < 0
  · refine ⟨1,q,negQ b,by simp only [test,(hq.mpr hn),ite_true]; rfl,?_,?_⟩
    · intro x hx
      exact ha.1 _ (lt_of_le_of_lt hx.2 (by rw [neg_val]; exact neg_neg_of_pos hb)).ne
    simp only [neg_val,one_ne_zero,ite_false,ite_true]
    rw [mem_basin_iff_neg hf a.field_zero hn]
    constructor
    · intro H y hxy hy
      by_cases ht : y ≤ -val b
      · simpa [Expr.field,hy.ne] using H y ⟨hxy,ht⟩
      exact (mem_basin_iff_neg hf a.field_zero (neg_neg_of_pos hb)).mp hl y
        (le_of_not_ge ht) hy
    · intro H y hy
      have hn' := hy.2.trans_lt (neg_neg_of_pos hb)
      simpa [Expr.field,hn'.ne] using H y hy.1 hn'
  · refine ⟨2,b,q,by simp only [test,mt hq.mp hn,ite_false]; rfl,?_,?_⟩
    · intro x hx
      exact ha.1 _ (hb.trans_le hx.1).ne'
    norm_num
    rcases (le_of_not_gt hn).eq_or_lt with hz|hp
    · rw [← hz]
      exact iff_of_true (fun _ h1 h2 => (hb.not_ge (h1.trans h2)).elim)
        (zero_mem_basin hf a.field_zero)
    rw [mem_basin_iff_pos hf a.field_zero hp]
    constructor
    · intro H y hy hyx
      by_cases ht : val b ≤ y
      · simpa [Expr.field,hy.ne'] using H y ht hyx
      exact (mem_basin_iff_pos hf a.field_zero hb).mp hr y hy (le_of_not_ge ht)
    · intro H y hy hyx
      have hp' := hb.trans_le hy
      simpa [Expr.field,hp'.ne'] using H y hp' hyx

/-- A positive answer is semidecidable without exact equality tests. -/
theorem membership_re :
    ∃ p : Input → Prop, REPred p ∧ ∀ a : Expr, a.Valid → ∀ r : QCode,
      InnerRadius a (val r) → ∀ q, (p (a.code,r,q) ↔ val q ∈ Basin a.field) := by
  obtain ⟨p,hp,he⟩ := CompactTests.accepts_re
  refine ⟨p ∘ test, Partrec.comp hp test_pr.to_comp, fun a ha r h q => ?_⟩
  obtain ⟨k,l,u,ht,hd,hh⟩ := h.characterize ha q
  rw [Function.comp_apply,ht,he _ _ _ _ hd, hh]

/-- The decision procedure accepts the radius as part of its input. -/
theorem membership (hc : CompactTests) :
    ∃ c : Input →. ℕ, Partrec c ∧ ∀ a : Expr, a.Valid → ∀ r : QCode,
      InnerRadius a (val r) → ∀ q, ∃ y ∈ c (a.code,r,q), (y = 1 ↔ val q ∈ Basin a.field) := by
  obtain ⟨c,hc,he⟩ := hc
  refine ⟨_,hc.comp test_pr.to_comp, fun a ha r h q => ?_⟩
  obtain ⟨k,l,u,ht,hd,hh⟩ := h.characterize ha q
  obtain ⟨y,hy,hy'⟩ := he _ _ _ _ hd
  rw [ht]
  exact ⟨y,hy,hy'.trans hh⟩

end InnerRadius

theorem InnerRoutine.membership {D : Expr → Prop} (h : InnerRoutine D)
    (hd : ∀ a, D a → a.Valid) (hc : CompactTests) : MembershipRoutine D := by
  obtain ⟨c,hc,he⟩ := InnerRadius.membership hc
  obtain ⟨r,hr,hr'⟩ := h
  have hp : Primrec (fun p : (ℕ × QCode) × QCode => (p.1.1,p.2,p.1.2)) :=
    (Primrec.fst.comp .fst).pair (Primrec.snd.pair (Primrec.snd.comp .fst))
  have hi := (hr.comp (Computable.fst (β := QCode))).bind (hc.comp hp.to_comp).to₂
  refine ⟨_,hi,fun a ha q => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hr' _ ha
  rw [Part.eq_some_iff.mpr hb,Part.bind_some]
  exact he a (hd a ha) b hb' q

end Scalar
