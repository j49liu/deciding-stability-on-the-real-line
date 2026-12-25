import Scalar.AnalyticReduction
import Scalar.Hierarchy

/-!
# Eventual sign and the local decision problem

The two certificate searches need be complementary only on the promise. Arbitrary
behavior elsewhere is allowed, even simultaneous acceptance of opposite signs.
-/
namespace Scalar
open Filter Topology Set

/-- A promise version of Post's theorem for decision on expression codes. -/
theorem solves_of_searches {D P : Expr → Prop} {A B : ℕ → Prop} (ha : REPred A)
    (hb : REPred B) (h : ∀ a, D a → ((A a.code ↔ P a) ∧ (B a.code ↔ ¬ P a))) :
    Solves D P := by
  obtain ⟨k,hk,hs⟩ := Partrec.merge' (ha.map (Computable.const (1:ℕ)).to₂)
    (hb.map (Computable.const (0:ℕ)).to₂)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hk)
  refine ⟨c, fun a hd => ?_⟩
  rw [hc]
  have hj := hs a.code
  simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff, exists_prop,
    and_true, exists_const] at hj
  have hm : (k a.code).Dom := by
    apply hj.2.mpr
    simp [Part.map, (h a hd).1, (h a hd).2, Part.assert]
    exact Classical.em _
  obtain ⟨b,hb'⟩ := Part.dom_iff_mem.mp hm
  refine ⟨b,hb',?_⟩
  have ho := hj.1 b hb'
  have ht := h a hd
  grind

theorem Solves.conj {D P Q : Expr → Prop} (h : Solves D P) (k : Solves D Q) :
    Solves D (fun a => P a ∧ Q a) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  let test (m n : ℕ) : ℕ := if m = 1 ∧ n = 1 then 1 else 0
  have ht : Primrec₂ test :=
    (Primrec.ite ((Primrec.eq.comp .fst (.const _)).and (Primrec.eq.comp .snd (.const _)))
      (.const _) (.const _)).to₂
  have hm := (Nat.Partrec.Code.eval_part.comp (.const c) (Computable.id (α := ℕ))).bind
    (((Nat.Partrec.Code.eval_part.comp (.const d) (Computable.fst (α := ℕ) (β := ℕ))).map
      (ht.comp (Primrec.snd.comp .fst) .snd).to₂.to_comp).to₂)
  obtain ⟨z,hz⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hm)
  refine ⟨z,fun a ha => ?_⟩
  obtain ⟨m,hm,hp⟩ := hc a ha
  obtain ⟨n,hn,hq⟩ := hd a ha
  refine ⟨test m n,?_,by simp [test,hp,hq]⟩
  rw [hz]
  exact Part.mem_bind_iff.mpr ⟨m,hm,(Part.mem_map_iff _).mpr ⟨n,hn,rfl⟩⟩

namespace Tail

def Promise (a : Expr) : Prop := ∀ᶠ x in atTop, a.Defined x ∧ a.eval x ≠ 0

def Positive (a : Expr) : Prop := ∀ᶠ x in atTop, 0 < a.eval x

def Negative (a : Expr) : Prop := ∀ᶠ x in atTop, a.eval x < 0

theorem sign_dichotomy {a : Expr} (h : Promise a) : Positive a ∨ Negative a := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hc : ContinuousOn a.eval (Ici M) :=
    fun x hx => (Expr.analyticAt_eval (hM x hx).1).continuousAt.continuousWithinAt
  rcases (hM M le_rfl).2.lt_or_gt with hn|hp
  · right
    refine eventually_atTop.2 ⟨M,fun x hx => lt_of_not_ge fun he => ?_⟩
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx
      (hc.mono Icc_subset_Ici_self) (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,he⟩)
    exact (hM y hy.1).2 hy'
  · left
    refine eventually_atTop.2 ⟨M,fun x hx => lt_of_not_ge fun he => ?_⟩
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hx
      (hc.mono Icc_subset_Ici_self) (show (0:ℝ) ∈ Icc _ _ from ⟨he,hp.le⟩)
    exact (hM y hy.1).2 hy'

theorem negative_iff {a : Expr} (h : Promise a) : Negative a ↔ ¬Positive a := by
  refine ⟨fun hn hp => ?_, fun hp => (sign_dichotomy h).resolve_left hp⟩
  obtain ⟨x, hx, hy⟩ := (Filter.Eventually.and hn hp).exists
  exact hx.not_ge hy.le

/-- The interface to the effective search. A certificate only has to prove
visits at arbitrarily late times. No stabilizing time may be assumed known. -/
structure Certificates where
  accepts : ℕ → Bool → ℕ → Prop
  check : ComputablePred (fun p : (ℕ × Bool) × ℕ => accepts p.1.1 p.1.2 p.2)
  sound : ∀ a : Expr, Promise a → ∀ s k, accepts a.code s k →
    ∀ T : ℝ, ∃ t ≥ T, if s then 0 < a.eval t else a.eval t < 0
  complete : ∀ a : Expr, Promise a → ∃ s k, accepts a.code s k

theorem Certificates.solves (C : Certificates) : Solves Promise Positive := by
  have hr : ∀ s, REPred (fun n => ∃ k, C.accepts n s k) := by
    intro s
    apply exists_re (P := fun n k => C.accepts n s k)
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_,(Computable.fst.pair (.const s)).pair .snd, fun _ => Iff.rfl⟩ C.check
  apply solves_of_searches (hr true) (hr false)
  intro a ha
  have ht : (∃ k, C.accepts a.code true k) → Positive a := by
    rintro ⟨k,hk⟩
    refine (sign_dichotomy ha).resolve_right fun hn => ?_
    obtain ⟨T,hT⟩ := eventually_atTop.1 hn
    obtain ⟨t,ht,hp⟩ := C.sound a ha true k hk T
    exact (hT t ht).not_ge (le_of_lt (by simpa using hp))
  have hf : (∃ k, C.accepts a.code false k) → ¬Positive a := by
    rintro ⟨k,hk⟩ hp
    obtain ⟨T,hT⟩ := eventually_atTop.1 hp
    obtain ⟨t,ht,hn⟩ := C.sound a ha false k hk T
    exact (hT t ht).not_ge (le_of_lt (by simpa using hn))
  obtain ⟨s,k,hk⟩ := C.complete a ha
  cases s
  · exact ⟨⟨ht,fun hp => (hf ⟨k,hk⟩ hp).elim⟩,⟨hf,fun _ => ⟨k,hk⟩⟩⟩
  · exact ⟨⟨ht,fun _ => ⟨k,hk⟩⟩,⟨hf,fun hp => (hp (ht ⟨k,hk⟩)).elim⟩⟩
end Tail
end Scalar
