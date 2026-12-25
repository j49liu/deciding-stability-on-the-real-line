import Scalar.TubeComplete
import Scalar.TubeBox

/-!
# Effective certification of uniform tube guards

A single arithmetic check verifies that the output box lies inside
the requested box. The remaining proof consists of regularity, sign,
and decay assertions about finitely many expressions. The common
generic set is independent of the three input lists.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

variable {I : Identities} {C : ChartTests} {W U : RBox} {d p o : List MExpr}

theorem ok_sound (h : ok I C (guardCode d p o U W)) : Fits W U ∧ Uniform d p o W := by
  simp only [ok,guardCode,group_spec] at h
  obtain ⟨hf,hd,hp,ho⟩ := h
  refine ⟨hf.fits,fun ε he => compact_tube ?_⟩
  intro c hc
  have dom : ∀ᶠ y in tube c, ∀ a ∈ d, a.Defined (env y) :=
    all_list (P := fun (a : MExpr) y => a.Defined (env y)) fun a ha =>
      (sound rfl hc (hd a ha)).1
  have pos : ∀ᶠ y in tube c, ∀ a ∈ p, a.Defined (env y) ∧ 0 < a.eval (env y) := by
    apply all_list (P := fun (a : MExpr) y => a.Defined (env y) ∧ 0 < a.eval (env y))
    intro a ha
    have hh := sound rfl hc (hp a ha)
    exact hh.1.and (hh.2.pos rfl)
  have dec : ∀ᶠ y in tube c, ∀ a ∈ o, a.Defined (env y) ∧ |a.eval (env y)| < ε := by
    apply all_list (P := fun (a : MExpr) y => a.Defined (env y) ∧ |a.eval (env y)| < ε)
    intro a ha
    have hh := sound rfl hc (ho a ha)
    have ht := (hh.2.small rfl).abs
    rw [abs_zero] at ht
    exact hh.1.and (ht.eventually_lt_const he)
  filter_upwards [dom,pos,dec] with y hy hy' hy''
  simp only [Guards,regularOn,point_env]
  exact ⟨hy,hy',hy''⟩

theorem joint_at {w : List ℝ} (hj : Joint d p o w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in tube w.get, (∀ a ∈ d, a.Defined (env y)) ∧
      (∀ a ∈ p, a.Defined (env y) ∧ 0 < value a y) ∧
      (∀ a ∈ o, a.Defined (env y) ∧ |value a y| < ε) := by
  simpa only [AtPoint,Guards,regularOn,point_env,approach,tube,value] using hj ε he

theorem ok_complete {w : List ℝ} (hw : Good w.get) (hu : inBox w U)
    (hj : Joint d p o w) (hd : TameList d w) (hp : TameList p w) (ho : TameList o w)
    (I : Identities) (C : ChartTests) :
    ∃ W, inBox w W ∧ ok I C (guardCode d p o U W) := by
  obtain ⟨V,hV⟩ := shrink w.get
  let X : Context w.get := ⟨I,C,V,hV⟩
  have h1 := joint_at hj one_pos
  have dom : ∀ᶠ r in atTop, ∀ a ∈ d, Provable (rule I C) (V r) (0,a) := by
    apply all_list (P := fun a r => Provable (rule I C) (V r) (0,a))
    intro a ha
    exact X.complete hw (hd a ha) (Or.inl rfl) (h1.mono fun _ h => h.1 a ha)
      (by constructor <;> simp)
  have pos : ∀ᶠ r in atTop, ∀ a ∈ p, Provable (rule I C) (V r) (2,a) := by
    apply all_list (P := fun a r => Provable (rule I C) (V r) (2,a))
    intro a ha
    exact X.complete hw (hp a ha) (by simp [Mode]) (h1.mono fun _ h => (h.2.1 a ha).1)
      ⟨by simp,fun _ => h1.mono fun _ h => (h.2.1 a ha).2,by simp,by simp⟩
  have dec : ∀ᶠ r in atTop, ∀ a ∈ o, Provable (rule I C) (V r) (3,a) := by
    apply all_list (P := fun a r => Provable (rule I C) (V r) (3,a))
    intro a ha
    refine X.complete hw (ho a ha) (by simp [Mode]) (h1.mono fun _ h => (h.2.2 a ha).1)
      ⟨by simp,by simp,fun _ => Metric.tendsto_nhds.mpr fun ε he => ?_,by simp⟩
    filter_upwards [joint_at hj he] with y hy
    rw [Real.dist_eq,sub_zero]
    exact (hy.2.2 a ha).2
  have hs := hV.strict (U := U) (by simpa using hu)
  obtain ⟨r,hr⟩ := (hs.and (dom.and (pos.and dec))).exists
  refine ⟨V r,by simpa using hV.inside r,?_⟩
  simp only [ok,guardCode,group_spec]
  exact hr

def checks (I : Identities) (C : ChartTests) : TubeChecks where
  Good w := Asymptotic.Good w.get
  ok := ok I C
  re := ok_re I C
  sound := fun _ _ _ _ _ => ok_sound
  complete := fun _ hw _ _ _ _ hu hj hd hp ho => ok_complete hw hu hj hd hp ho I C

theorem exists_checks (sc : Schanuel) (C : ChartTests) :
    ∃ h : TubeChecks, ∀ w, h.Good w ↔ Asymptotic.Good w.get := by
  obtain ⟨I⟩ := identities sc
  exact ⟨checks I C,fun _ => Iff.rfl⟩

end Scalar.Tail.Tubes
