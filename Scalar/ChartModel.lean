import Scalar.ChartWeight

/-!
# Models of rational powers and exponential monomials

The logarithmic weights give an exact multiplicative family. Enlarging
a separated space embeds every old monomial without changing its value
or the classification as small.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Real
open scoped Topology

variable {d : ℕ} {c : Ang d} {L L' : Submodule ℚ (Term d)}

theorem positive_basis (V : Type) [AddCommGroup V] [LinearOrder V]
    [Module ℚ V] [Module.Finite ℚ V] [IsOrderedAddMonoid V] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℚ V), Monomial.Pos b := by
  let b := Module.finBasis ℚ V
  let u : Fin (Module.finrank ℚ V) → ℚˣ := fun i => if 0 < b i then 1 else -1
  refine ⟨_,inferInstance,b.unitsSMul u,fun i => ?_⟩
  rw [Module.Basis.unitsSMul_apply]
  by_cases h : 0 < b i
  · simp [u,h]
  · have hn := lt_of_le_of_ne (le_of_not_gt h) (b.ne_zero i)
    simpa [u,h,Units.smul_def] using hn

namespace Weight

def model (hs : Separated c L) (v : Weight hs) (p : Point d) : ℝ := exp (-logVal v p)

variable {hs : Separated c L}

theorem near {v : Weight hs} (hv : 0 < v) :
    ∀ᶠ y in 𝓝 c, Tendsto (model hs v) (tube y) (𝓝 0) := by
  filter_upwards [(dominates_iff.mpr hv).near] with y hy
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hy)

theorem grows {v : Weight hs} (hv : v < 0) : Grows c (model hs v) := by
  obtain ⟨r,hr,h⟩ := dominates_iff.mpr (neg_pos.mpr hv)
  refine ⟨1,r,one_pos,hr,?_⟩
  filter_upwards [h,(show Tendsto Prod.fst (tube c) atTop from tendsto_fst).eventually
    (eventually_gt_atTop 0)] with p hp hp'
  rw [logVal_neg] at hp
  rw [one_mul,rpow_def_of_pos hp',mul_comm]
  exact exp_le_exp.mpr hp

theorem scales (hs : Separated c L) [Module.Finite ℚ L] : Scales c (model hs) where
  basis := positive_basis _
  pos _ := Eventually.of_forall fun _ => exp_pos _
  zero := Eventually.of_forall fun _ => by simp [model]
  add v w := Eventually.of_forall fun p => by simp [model,logVal_add,exp_add,mul_comm]
  near _ h := near h
  small _ h := (near h).self_of_nhds
  grows _ h := grows h

theorem extend {hs' : Separated c L'} (hle : L ≤ L') :
    Extends (model hs) (model hs') := by
  rintro ⟨a,E⟩
  let E' : L' := ⟨E.val,hle E.property⟩
  refine ⟨index hs' a E',?_,rfl⟩
  change 0 < index hs a E → 0 < index hs' a E'
  rw [← dominates_iff,← dominates_iff]
  exact id

theorem power (hs : Separated c L) (a : ℚ) :
    Rep c (model hs) (fun p => p.1 ^ (a : ℝ)) := by
  apply (Rep.atom (M := model hs) (index hs (-a) 0)).congr
  filter_upwards [(show Tendsto Prod.fst (tube c) atTop from tendsto_fst).eventually
    (eventually_gt_atTop 0)] with p hp
  change exp (-(((-a : ℚ) : ℝ) * log p.1 + 0)) = _
  simp [rpow_def_of_pos hp,mul_comm]

theorem exponential (hs : Separated c L) (E : Term d) (hE : E ∈ L) :
    Rep c (model hs) (fun p => Real.exp (E p)) := by
  apply (Rep.atom (M := model hs) (index hs 0 (-⟨E,hE⟩))).congr
  refine Eventually.of_forall fun p => ?_
  change exp (-(((0 : ℚ) : ℝ) * log p.1 + -E p)) = _
  simp

end Weight
end Scalar.Tail.Asymptotic
