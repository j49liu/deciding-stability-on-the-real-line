import Scalar.ChartHeight
import Scalar.LocalLimits

/-!
# Sign, growth, and bounded limits at a generic angle

A single genericity condition works at all heights. In the bounded
case the limit holds on each tube with a nearby center, so that the
derivative limits apply to the very same coefficient.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter
open scoped Topology

variable {d : ℕ} {c : Ang d} {S : Set (Term d)} {A : Term d} {h : ℕ}

theorem TameWithin.represented (ha : TameWithin c S h A) (hc : Good c) :
    ∃ (L : Submodule ℚ (Term d)) (_ : Module.Finite ℚ L), L ≤ available c S h ∧
      ∃ hs : Separated c L, Rep c (Weight.model hs) A := by
  obtain ⟨F,hF,hFS,hA⟩ := ha.finite
  obtain ⟨L,hL,hs,hr⟩ := height hc hF h
  refine ⟨L,available_finite hF hL,hL.trans (Submodule.span_mono ?_),hs,hr A hA⟩
  rintro E ⟨he,k,hk,ht⟩
  exact ⟨hFS he,k,hk,ht.mono hFS le_rfl⟩

theorem TameWithin.eventual_sign (ha : TameWithin c S h A) (hc : Good c) :
    (∀ᶠ p in tube c, A p = 0) ∨ (∀ᶠ p in tube c, 0 < A p) ∨ (∀ᶠ p in tube c, A p < 0) := by
  obtain ⟨L,_,_,hs,hr⟩ := ha.represented hc
  exact hr.eventual_sign hc (Weight.scales hs)

theorem trichotomy (hc : Good c) (ha : TameWithin c S h A) :
    (∃ a : Ang d → ℝ, Coefficient c a ∧ AnalyticAt ℝ a c ∧
      ∀ᶠ y in 𝓝 c, Tendsto A (tube y) (𝓝 (a y))) ∨ Grows c A ∨ Grows c (-A) := by
  obtain ⟨L,_,_,hs,hr⟩ := ha.represented hc
  have hm := Weight.scales hs
  exact (hr.classify hc hm).imp_left fun h => h.limit hm

theorem Good.trichotomy (hc : Good c) : Trichotomy c :=
  fun _ _ ha => Asymptotic.trichotomy hc ha

theorem TameWithin.limits (ha : TameWithin c S h A) (hc : Good c) (hb : Bounded c A) :
    ∃ a, Coefficient c a ∧ AnalyticAt ℝ a c ∧ LocalLimits c A a ∧
      LocalLimits c (along time A) 0 ∧
      ∀ i, LocalLimits c (along (turn (axis i)) A) (fun y => fderiv ℝ a y (axis i)) := by
  have ht := hc.trichotomy
  have hA := ha.mono (Set.subset_univ S) le_rfl
  obtain ⟨a,h1,h2,h3⟩ := ht.bounded hA hb
  exact ⟨a,h1,h2,h3,h3.timeD ht hA,fun i => h3.angleD ht hA h2 i⟩

end Scalar.Tail.Asymptotic
