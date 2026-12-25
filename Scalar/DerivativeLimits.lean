import Scalar.TameDerivative
import Scalar.SlopeLimit

/-! The two derivative limits in the bounded case of the asymptotics lemma. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Set Topology

variable {d : ℕ} {c : Ang d} {S : Set (Term d)} {h : ℕ} {F : Term d}

def Classifies (c : Ang d) : Prop := ∀ h F, Tame c h F → Classified (tube c) F

def LocalLimits (c : Ang d) (F : Term d) (a : Ang d → ℝ) : Prop :=
  ∀ᶠ w in 𝓝 c, Tendsto F (tube w) (𝓝 (a w))

def time (p : Point d) : Point d := (p.1,0)
def turn (v : Ang d) (_ : Point d) : Point d := (0,v)
def axis (i : Fin d) : Ang d := Pi.single i 1

theorem TameWithin.timeD (hF : TameWithin c S h F) :
    TameWithin c S h (along time F) := by
  apply hF.total le_rfl
  · simpa [time] using (TameWithin.power (c := c) (S := S) (h := h) 1)
  · intro i; exact .zero

theorem TameWithin.angleD (hF : TameWithin c S h F) (i : Fin d) :
    TameWithin c S h (along (turn (axis i)) F) := by
  apply hF.total le_rfl .zero
  intro k
  by_cases hk : k = i
  · subst k; simpa [turn,axis] using (TameWithin.rat (c := c) (S := S) (h := h) 1)
  · simpa [turn,axis,Pi.single_eq_of_ne hk] using! (TameWithin.zero (c := c) (S := S) (h := h))

variable {a : Ang d → ℝ}

theorem limit_time (hF : Tame c h F) (hc : Classified (tube c) (along time F))
    {b : ℝ} (hl : Tendsto F (tube c) (𝓝 b)) :
    Tendsto (along time F) (tube c) (𝓝 0) := by
  let φ (s : ℝ) (x : Point d) : Point d := (Real.exp s * x.1,x.2)
  have ht : Tendsto (fun p : ℝ × Point d => φ p.1 p.2) (𝓝 0 ×ˢ tube c) (tube c) :=
    (Tendsto.pos_mul_atTop (Real.exp_pos _) tendsto_fst.rexp
      (tendsto_fst.comp tendsto_snd)).prodMk (tendsto_snd.comp tendsto_snd)
  refine flow_limit (F := F) (flow := φ) (by simp [φ]) ht ?_ ?_ (hasDerivAt_const 0 b) hc
  · filter_upwards [ht.eventually hF.smooth] with p hp
    have hs := ((Real.hasDerivAt_exp p.1).mul_const p.2.1).prodMk
      (hasDerivAt_const p.1 p.2.2)
    exact (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hs
  · exact Eventually.of_forall fun s =>
      hl.comp ((tendsto_fst.const_mul_atTop (Real.exp_pos s)).prodMk tendsto_snd)

theorem limit_turn (hF : Tame c h F) (hl : LocalLimits c F a)
    (ha : DifferentiableAt ℝ a c) (v : Ang d)
    (hv : Classified (tube c) (along (turn v) F)) :
    Tendsto (along (turn v) F) (tube c) (𝓝 (fderiv ℝ a c v)) := by
  let φ (s : ℝ) (x : Point d) : Point d := (x.1,x.2 + s • v)
  have ht : Tendsto (fun p : ℝ × Point d => φ p.1 p.2) (𝓝 0 ×ˢ tube c) (tube c) := by
    have hw : Tendsto (fun p : ℝ × Point d => p.2.2) (𝓝 0 ×ˢ tube c) (𝓝 c) :=
      tendsto_snd.comp tendsto_snd
    exact (tendsto_fst.comp tendsto_snd).prodMk
      (by simpa using! hw.add (tendsto_fst.smul_const v))
  refine flow_limit (F := F) (flow := φ) (u := fun s => a (c + s • v)) (by simp [φ]) ht ?_ ?_
    (ha.hasFDerivAt.hasLineDerivAt v) hv
  · filter_upwards [ht.eventually hF.smooth] with p hp
    have hs : HasDerivAt (fun s => φ s p.2) (0,v) p.1 := by
      apply (hasDerivAt_const p.1 p.2.1).prodMk
      simpa using ((hasDerivAt_id' p.1).smul_const v).const_add p.2.2
    exact (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hs
  · have hw : Tendsto (fun s : ℝ => c + s • v) (𝓝 0) (𝓝 c) := by
      simpa using! (continuous_const.add (continuous_id.smul (continuous_const (y := v))) :
        Continuous (fun s : ℝ => c + s • v)).tendsto 0
    filter_upwards [hw.eventually hl] with s hs
    exact hs.comp (tendsto_fst.prodMk (tendsto_snd.add_const (s • v)))

theorem limit_angle (hc : Classifies c) (hF : Tame c h F) (hl : LocalLimits c F a)
    (ha : DifferentiableAt ℝ a c) (i : Fin d) :
    Tendsto (along (turn (axis i)) F) (tube c) (𝓝 (fderiv ℝ a c (axis i))) :=
  limit_turn hF hl ha _ (hc _ _ (hF.angleD i))

end Scalar.Tail.Asymptotic
