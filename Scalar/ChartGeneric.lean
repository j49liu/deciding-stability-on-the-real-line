import Scalar.ChartLeading
import Scalar.Germ

/-!
# A common generic parameter

An elementary coefficient that is nonzero somewhere on its regular
domain cannot vanish on any open subset of that domain. Baire's theorem
gives a dense set of parameters avoiding accidental zeros simultaneously
for all coefficients. The argument uses the identity theorem already
proved for the multivariate syntax.
-/

namespace Scalar.Tail.Chart

open Filter Set MExpr
open scoped Topology

/-- At θ, no defined coefficient happens to vanish unless it vanishes
identically at all its regular points. -/
def GenericPoint (θ : Point) : Prop :=
  ∀ a : MExpr, a.Defined θ → a.eval θ = 0 → ∀ x, a.Defined x → a.eval x = 0

private def good (a : MExpr) : Set Point :=
  {θ | a.Defined θ → a.eval θ = 0 → ∀ x, a.Defined x → a.eval x = 0}

private theorem good_dense (sc : Schanuel) (a : MExpr) : Dense (interior (good a)) := by
  rw [dense_iff_inter_open]
  intro U ho hn
  by_cases h : ∃ θ ∈ U, a.Defined θ ∧ a.eval θ ≠ 0
  · obtain ⟨θ,hθ,hd,he⟩ := h
    refine ⟨θ,hθ,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact ((MExpr.continuousAt hd).eventually_ne he).mono fun _ hne _ hz => (hne hz).elim
  · push Not at h
    obtain ⟨θ,hθ⟩ := hn
    refine ⟨θ,hθ,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hθ) ?_)⟩
    intro y hy hd _ x hx
    have hz : ∀ᶠ z in 𝓝 y, a.eval z = 0 := by
      filter_upwards [ho.mem_nhds hy,regular_near hd] with z hz hg
      exact h z hz hg
    exact (sc.multiTransport hd hx hz).self_of_nhds

theorem generic_dense (sc : Schanuel) : Dense {θ | GenericPoint θ} := by
  let : Countable MExpr := MExpr.code_injective.countable
  apply (dense_iInter_of_isOpen (fun _ => isOpen_interior) (good_dense sc)).mono
  intro θ h a
  exact interior_subset (mem_iInter.mp h a)

/-- Default to zero outside the domain to represent coefficients on a
single ambient parameter space. -/
noncomputable def coefficient (a : MExpr) (x : Point) : ℝ := by
  classical
  exact if a.Defined x then a.eval x else 0

theorem coefficient_eq {a : MExpr} {x : Point} (hx : a.Defined x) :
    coefficient a x = a.eval x := by simp [coefficient,hx]

theorem coefficient_continuous {a : MExpr} {x : Point} (hx : a.Defined x) :
    ContinuousAt (coefficient a) x := by
  apply (MExpr.continuousAt hx).congr
  filter_upwards [regular_near hx] with y hy
  exact (coefficient_eq hy).symm

theorem GenericPoint.generic {θ : Point} (hg : GenericPoint θ) {ι : Type}
    (a : Index ι → MExpr) (hd : ∀ n, (a n).Defined θ) :
    Generic (fun n => coefficient (a n)) θ := by
  intro n hn hz
  simp only [coefficient_eq (hd n)] at hz
  apply hn
  ext x
  simp only [coefficient, Pi.zero_apply]
  split
  · exact hg _ (hd n) hz _ ‹_›
  · rfl

end Scalar.Tail.Chart
