import Scalar.DerivativeLimits
import Scalar.ChartCoefficient

/-! Local versions of the derivative limits, needed on angle slices. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Set Topology

variable {d : ℕ} {c : Ang d} {S : Set (Term d)} {h : ℕ} {F : Term d}

theorem move_center {P : Point d → Prop} (h : ∀ᶠ p in tube c, P p) :
    ∀ᶠ z in 𝓝 c, ∀ᶠ p in tube z, P p := by
  obtain ⟨u,hu,v,hv,H⟩ := eventually_prod_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr hv] with z hz
  exact eventually_prod_iff.mpr ⟨u,hu,v,hz,H⟩

theorem Bounded.near (h : Bounded c F) : ∀ᶠ z in 𝓝 c, Bounded z F := by
  obtain ⟨b,hb⟩ := h
  exact (move_center hb).mono fun z hz => ⟨b,hz⟩

theorem TameWithin.near (hF : TameWithin c S h F) :
    ∀ᶠ z in 𝓝 c, TameWithin z S h F := by
  induction hF with
  | rat q => exact Eventually.of_forall fun _ => .rat q
  | power q => exact Eventually.of_forall fun _ => .power q
  | sinAngle i => exact Eventually.of_forall fun _ => .sinAngle i
  | cosAngle i => exact Eventually.of_forall fun _ => .cosAngle i
  | add _ _ i j => exact (i.and j).mono fun _ h => h.1.add h.2
  | sub _ _ i j => exact (i.and j).mono fun _ h => h.1.sub h.2
  | mul _ _ i j => exact (i.and j).mono fun _ h => h.1.mul h.2
  | div _ _ hn i j =>
    filter_upwards [i,j,move_center hn] with z h k l; exact h.div k l
  | sin _ hb i => exact (i.and hb.near).mono fun _ h => h.1.sin h.2
  | cos _ hb i => exact (i.and hb.near).mono fun _ h => h.1.cos h.2
  | exp _ hm i => exact i.mono fun _ h => h.exp hm
  | congr _ he i => exact (i.and (move_center he)).mono fun _ h => h.1.congr h.2

/-- The trichotomy at a single generic center. -/
def Trichotomy (c : Ang d) : Prop :=
  ∀ h F, Tame c h F →
    (∃ a, Coefficient c a ∧ AnalyticAt ℝ a c ∧ LocalLimits c F a) ∨ Grows c F ∨ Grows c (-F)

theorem Trichotomy.bounded (hc : Trichotomy c) (hF : Tame c h F) (hb : Bounded c F) :
    ∃ a, Coefficient c a ∧ AnalyticAt ℝ a c ∧ LocalLimits c F a :=
  (hc _ _ hF).resolve_right (by
    rintro (hp|hn)
    · exact hp.not_bounded hb
    · exact hn.not_bounded hb.neg)

theorem Trichotomy.classifies (hc : Trichotomy c) : Classifies c := by
  intro h F hF
  rcases hc _ _ hF with ⟨a,_,_,hl⟩|hp|hn
  · exact Or.inl ⟨a c,(show ∀ᶠ z in 𝓝 c, Tendsto F (tube z) (𝓝 (a z)) from hl).self_of_nhds⟩
  · exact Or.inr (Or.inl hp.tendsto)
  · exact Or.inr (Or.inr (by simpa [Function.comp_def] using! tendsto_neg_atTop_atBot.comp hn.tendsto))

variable {a : Ang d → ℝ}

theorem LocalLimits.center (hl : LocalLimits c F a) : Tendsto F (tube c) (𝓝 (a c)) :=
  (show ∀ᶠ z in 𝓝 c, Tendsto F (tube z) (𝓝 (a z)) from hl).self_of_nhds

theorem LocalLimits.near (hl : LocalLimits c F a) : ∀ᶠ z in 𝓝 c, LocalLimits z F a :=
  eventually_eventually_nhds.mpr hl

theorem LocalLimits.timeD (hl : LocalLimits c F a) (hc : Trichotomy c) (hf : Tame c h F) :
    LocalLimits c (along time F) (fun _ => 0) := by
  have ht := limit_time hf (hc.classifies _ _ hf.timeD) hl.center
  obtain ⟨_,_,_,hlim⟩ := hc.bounded hf.timeD (Bounded.of_tendsto ht)
  filter_upwards [hlim,hf.near,hl] with z hz h1 h2
  exact limit_time h1 (Or.inl ⟨_,hz⟩) h2

theorem LocalLimits.angleD (hl : LocalLimits c F a) (hc : Trichotomy c)
    (hf : Tame c h F) (ha : AnalyticAt ℝ a c) (i : Fin d) :
    LocalLimits c (along (turn (axis i)) F) (fun z => fderiv ℝ a z (axis i)) := by
  have ht := limit_angle hc.classifies hf hl ha.differentiableAt i
  obtain ⟨_,_,_,hlim⟩ := hc.bounded (hf.angleD i) (Bounded.of_tendsto ht)
  filter_upwards [hlim,hf.near,hl.near,ha.eventually_analyticAt] with z hz h1 h2 h3
  exact limit_turn h1 h2 h3.differentiableAt _ (Or.inl ⟨_,hz⟩)

end Scalar.Tail.Asymptotic
