import Scalar.AnalyticReduction
import Scalar.AnalyticEval
import Scalar.BasinReduction

/-!
# A radius routine for analytic sinks decides zero recognition

The routine may return any positive rational. To exploit it we evaluate
the original expression with increasing precision until the certified
error is less than a quarter of the returned radius.
-/

namespace Scalar
open Set Filter

namespace Numeric

/-- Search over a total primitive recursive relation. -/
theorem find_witness {α : Type} [Primcodable α] {P : α → ℕ → Prop}
    (hp : PrimrecRel P) :
    ∃ f : α →. ℕ, Partrec f ∧
      ∀ a, (∃ n, P a n) → ∃ n ∈ f a, P a n := by
  classical
  let p : α → ℕ →. Bool := fun a n ↦ Part.some (decide (P a n))
  have hr : Partrec (fun a ↦ Nat.rfind (p a)) :=
    Partrec.rfind hp.computablePred.decide.partrec
  refine ⟨_,hr,fun a h ↦ ?_⟩
  have hx : (Nat.rfind (p a)).Dom := by
    rw [Nat.rfind_dom]
    simpa [p] using h
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp hx
  exact ⟨n, hn, by simpa [p] using Nat.rfind_spec hn⟩

def closeEnough (p : ℕ × QCode) (n : ℕ) : Prop :=
  let b := sample p.1 (natQ 0) n
  b.Valid ∧ ltQ (mulQ (natQ 4) b.2.1) p.2

def compareHalf (p : ℕ × QCode) (n : ℕ) : ℕ :=
  if ltQ (mulQ (natQ 2) (absQ (sample p.1 (natQ 0) n).1)) p.2 then 1 else 0

private theorem sampleZero_pr : Primrec
    fun p : (ℕ × QCode) × ℕ ↦ sample p.1.1 (natQ 0) p.2 :=
  (sample_pr.comp ((Primrec.fst.comp .fst).pair ((Primrec.const (natQ 0)).pair .snd))).of_eq
    (fun _ ↦ rfl)

theorem closeEnough_pr : PrimrecRel closeEnough :=
  (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp sampleZero_pr)) (.const true)).and
    (ltQ_pr.comp (mulQ_pr.comp (.const (natQ 4))
      (Primrec.fst.comp (Primrec.snd.comp sampleZero_pr))) (Primrec.snd.comp .fst))

theorem compareHalf_pr : Primrec₂ compareHalf :=
  (Primrec.ite (ltQ_pr.comp (mulQ_pr.comp (.const (natQ 2)) (absQ_pr.comp
    (Primrec.fst.comp sampleZero_pr))) (Primrec.snd.comp .fst)) (.const 1) (.const 0)).to₂

theorem enough_exists {a : Expr} (ha : a.Defined 0) {r : QCode} (hr : 0 < val r) :
    ∃ n, closeEnough (a.code,r) n := by
  have hd : a.Defined (val (natQ 0)) := by simpa using ha
  have hc := sample_converges hd
  have ht := hc.radius.eventually_lt_const (show 0 < val r / 4 by positivity)
  obtain ⟨n,hv,hn⟩ := (hc.good.and ht).exists
  refine ⟨n,hv,(ltQ_iff _ _).mpr ?_⟩
  simp only [mul_val,nat_val,Nat.cast_ofNat]
  linarith

theorem compareHalf_spec {a : Expr} {r : QCode} {n : ℕ}
    (hn : closeEnough (a.code,r) n) (hgap : a.eval 0 ≠ 0 → val r ≤ |a.eval 0|) :
    compareHalf (a.code,r) n = 1 ↔ a.eval 0 = 0 := by
  have hc := (enclosure_sound a (n := n) (Box.pt_contains (natQ 0)) hn.1).2
  let b := sample a.code (natQ 0) n
  have hbx : b.Contains (a.eval 0) := by simpa [b,sample] using hc
  have hsmall : 4 * val b.2.1 < val r := by simpa [b,ltQ_iff] using hn.2
  have hmax := hbx.bound
  simp only [compareHalf,ite_eq_left_iff,zero_ne_one,imp_false,not_not,ltQ_iff,mul_val,
    nat_val,Nat.cast_ofNat,abs_val]
  change 2 * |val b.1| < val r ↔ a.eval 0 = 0
  constructor
  · intro h
    by_contra hne
    linarith [hgap hne,hbx.nonneg]
  · intro hz
    rw [hz] at hbx
    simp only [Box.Contains,zero_sub,abs_neg] at hbx
    linarith [abs_nonneg (val b.1)]

theorem zero_of_gap_routine {f : ℕ →. QCode} (hf : Partrec f)
    (hs : ∀ a : Expr, a.Defined 0 → ∃ r ∈ f a.code,
      0 < val r ∧ (a.eval 0 ≠ 0 → val r ≤ |a.eval 0|)) : ZeroTest := by
  obtain ⟨s,hs',hfind⟩ := find_witness closeEnough_pr
  have hcmp := hs'.map compareHalf_pr.to_comp
  have hdec := hf.bind hcmp.to₂
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hdec)
  refine ⟨c,fun a ha ↦ ?_⟩
  obtain ⟨q,hq,hpos,hgap⟩ := hs a ha
  obtain ⟨n,hn,hen⟩ := hfind (a.code,q) (enough_exists ha hpos)
  refine ⟨_,?_,compareHalf_spec hen hgap⟩
  rw [hc]
  exact Part.mem_bind_iff.mpr ⟨q,hq,(Part.mem_map_iff _).mpr ⟨n,hn,rfl⟩⟩

end Numeric

namespace AnalyticReduction

/-- Proposition 4.5, uniform lower bound for either radius task. The
answer need not satisfy both conditions, nor identify which one it satisfies. -/
theorem radius_implies_zero
    (h : RationalProcedure analyticBoundedSink (fun a r ↦ 0 < r ∧
      ((∀ x, x ≠ 0 → |x| < r → a.field x ≠ 0) ∨ Ioo (-r) r ⊆ Basin a.field))) :
    ZeroTest := by
  obtain ⟨c,hc,hs⟩ := h
  obtain ⟨g,hg,he⟩ := CanBuild.radial_code
  apply Numeric.zero_of_gap_routine (hc.comp hg.to_comp)
  intro a ha
  obtain ⟨q,hq,hpos,hgood⟩ := hs _ (radial_sink ha)
  exact ⟨q,by rwa [he],hpos,radial_gap ha hgood⟩

end AnalyticReduction
end Scalar
