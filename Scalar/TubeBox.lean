import Scalar.TubeSearch

/-! # Compactness and the finite guard test -/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Numeric Asymptotic Search
open scoped Topology

variable {d : ℕ} {c : Ang d} {W U : RBox}

/-- Strict containment has a finite rational check. -/
def Strict (W U : RBox) : Prop :=
  W.length = U.length ∧ ∀ i ∈ List.range W.length,
    lower U i < lower W i ∧ upper W i < upper U i

theorem Strict.fits (h : Strict W U) : Fits W U := by
  intro w hw
  have hw' := box_iff.mp (show inBox (List.ofFn w.get) W from by simpa)
  have hu : inBox (List.ofFn w.get) U := by
    refine box_iff.mpr ⟨h.1.symm.trans hw'.1,fun i => ?_⟩
    have hi := h.2 i (List.mem_range.mpr (hw'.1.symm ▸ i.isLt))
    exact ⟨hi.1.trans (hw'.2 i).1,(hw'.2 i).2.trans hi.2⟩
  simpa using hu

theorem Shrinks.strict {V : ℕ → RBox} (h : Shrinks c V) (hu : inBox (List.ofFn c) U) :
    ∀ᶠ r in atTop, Strict (V r) U := by
  obtain ⟨hU,hc⟩ := box_iff.mp hu
  have hi : ∀ᶠ r in atTop, ∀ i : Fin d, lower U i < lower (V r) i ∧
      upper (V r) i < upper U i := eventually_all.mpr fun i =>
    ((h.low i).eventually_const_lt (hc i).1).and ((h.high i).eventually_lt_const (hc i).2)
  filter_upwards [hi] with r hr
  refine ⟨(h.len _).trans hU.symm,fun i h' => ?_⟩
  exact hr ⟨i,by simpa [h.len] using h'⟩

theorem compact_tube {P : ℝ → List ℝ → Prop}
    (h : ∀ c ∈ closedBox W.length W, ∀ᶠ p in tube c, P p.1 (List.ofFn p.2)) :
    ∀ᶠ t in atTop, ∀ w, inBox w W → P t w := by
  have hc : IsCompact (closedBox W.length W) := isCompact_Icc
  have h' : ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (closedBox W.length W),
      P p.1 (List.ofFn p.2) :=
    hc.mem_prod_nhdsSet_of_forall (s := {p | P p.1 (List.ofFn p.2)}) h
  obtain ⟨T,hT,B,hB,hTB⟩ := eventually_prod_iff.mp h'
  filter_upwards [hT] with t ht w hw
  have hex (n : ℕ) (he : w.length = n) : ∃ c : Ang n, List.ofFn c = w := by
    subst n
    exact ⟨w.get,List.ofFn_get _⟩
  obtain ⟨c,rfl⟩ := hex _ (List.Forall₂.length_eq hw)
  have hi := (box_iff.mp hw).2
  exact hTB ht (subset_of_mem_nhdsSet hB
    (show c ∈ closedBox W.length W from ⟨fun i => (hi i).1.le,fun i => (hi i).2.le⟩))

theorem strict_re : REPred (fun x : RBox × RBox => Strict x.1 x.2) := by
  open Primrec in
    have hl := Primrec.eq.comp (list_length.comp (α := RBox × RBox) fst) (list_length.comp snd)
    refine both hl.computablePred.to_re ?_
    have ha : Primrec (fun x : (RBox × RBox) × ℕ => x.1.1.getD x.2 (natQ 0,natQ 0)) :=
      (list_getD _).comp (fst.comp fst) snd
    have hb : Primrec (fun x : (RBox × RBox) × ℕ => x.1.2.getD x.2 (natQ 0,natQ 0)) :=
      (list_getD _).comp (snd.comp fst) snd
    exact every (P := fun p : RBox × RBox => fun i =>
      lower p.2 i < lower p.1 i ∧ upper p.1 i < upper p.2 i)
      (list_range.comp (list_length.comp fst))
      (((ltQ_pr.comp (fst.comp hb) (fst.comp ha)).and
        (ltQ_pr.comp (snd.comp ha) (snd.comp hb))).computablePred.to_re.of_eq
          fun _ => by simp [lower,upper,ltQ_iff])

def Group (I : Identities) (C : ChartTests) (W : RBox) (k : ℕ) (l : List ℕ) :=
  ∀ n ∈ l, ∃ a : MExpr, a.code = n ∧ Provable (rule I C) W (k,a)

theorem group_spec (I : Identities) (C : ChartTests) (W : RBox) (k : ℕ) (l : List MExpr) :
    Group I C W k (l.map MExpr.code) ↔ ∀ a ∈ l, Provable (rule I C) W (k,a) := by
  simp [Group,MExpr.code_injective.eq_iff]

def ok (I : Identities) (C : ChartTests) (g : GuardCode) : Prop :=
  let (d,p,o,U,W) := g
  Strict W U ∧ Group I C W 0 d ∧ Group I C W 2 p ∧ Group I C W 3 o

theorem group_re (I : Identities) (C : ChartTests) (k : ℕ) :
    REPred (fun x : RBox × List ℕ => Group I C x.1 k x.2) := by
  open Primrec in
    refine every (P := fun x : RBox × List ℕ => fun n => ∃ a : MExpr, a.code = n ∧
      Provable (rule I C) x.1 (k,a)) snd ?_
    refine someR (P := fun x : (RBox × List ℕ) × ℕ => fun a : MExpr => a.code = x.2 ∧
      Provable (rule I C) x.1.1 (k,a)) ?_
    have hm : Primrec fun x : ((RBox × List ℕ) × ℕ) × MExpr => (x.1.1.1,k,x.2) :=
      (fst.comp (fst.comp fst)).pair ((const k).pair snd)
    have hp := Search.pre (provable_re (rule_re I C)) hm
    exact both (Primrec.eq.comp (code_pr.comp snd) (snd.comp fst)).computablePred.to_re hp

theorem ok_re (I : Identities) (C : ChartTests) : REPred (ok I C) := by
  open Primrec in
    have hw : Primrec (fun x : GuardCode => x.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
    exact both (pre strict_re (hw.pair (fst.comp (snd.comp (snd.comp snd)))))
      (both (pre (group_re I C 0) (hw.pair fst))
        (both (pre (group_re I C 2) (hw.pair (fst.comp snd)))
          (pre (group_re I C 3) (hw.pair (fst.comp (snd.comp snd))))))

end Scalar.Tail.Tubes
