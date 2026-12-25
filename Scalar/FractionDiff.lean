import Mathlib

/-! Extend a derivation to the fraction field using dual numbers. -/
noncomputable section
namespace Scalar.FractionDiff

open TrivSqZeroExt
open scoped nonZeroDivisors Differential

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  [IsFractionRing A K] (d : A → A) (hz : d 0 = 0) (ho : d 1 = 0)
  (ha : ∀ a b, d (a + b) = d a + d b) (hm : ∀ a b, d (a * b) = a * d b + b * d a)

private def pair (hz : d 0 = 0) (ho : d 1 = 0) (ha : ∀ a b, d (a + b) = d a + d b) (hm : ∀ a b, d (a * b) = a * d b + b * d a) : A →+* TrivSqZeroExt K K where
  toFun a := ⟨algebraMap A K a,algebraMap A K (d a)⟩
  map_zero' := by ext <;> simp [hz]
  map_one' := by ext <;> simp [ho]
  map_add' a b := by simp only [map_add,ha]; rfl
  map_mul' a b := by
    simp only [map_mul,hm,map_add]
    rw [mul_comm (algebraMap A K b) (algebraMap A K (d a))]
    rfl

include hz ho ha hm
theorem extension :
    ∃ D : Derivation ℤ K K, ∀ a : A, D (algebraMap A K a) = algebraMap A K (d a) := by
  let p := pair K d hz ho ha hm
  have h (a : A⁰) : IsUnit (p a) := by
    rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    exact fun he => nonZeroDivisors.ne_zero a.property
      (IsFractionRing.injective A K (he.trans (map_zero _).symm))
  let φ : K →+* TrivSqZeroExt K K := IsLocalization.lift h
  have hf (a : K) : (φ a).fst = a := by
    have he : (fstHom ℤ K K).toRingHom.comp φ = RingHom.id K := by
      apply IsLocalization.ringHom_ext A⁰
      ext x
      change (φ (algebraMap A K x)).fst = _
      rw [show φ (algebraMap A K x) = p x from IsLocalization.lift_eq h x]
      rfl
    exact DFunLike.congr_fun he a
  let L : K →+ K := (sndHom K K).toAddMonoidHom.comp φ.toAddMonoidHom
  refine ⟨⟨L.toIntLinearMap,?_,?_⟩,?_⟩
  · change (φ 1).snd = 0
    simp
  · intro a b
    change (φ (a*b)).snd = a * (φ b).snd + b * (φ a).snd
    simp [hf,mul_comm]
  · intro a
    change (φ (algebraMap A K a)).snd = _
    rw [show φ (algebraMap A K a) = p a from IsLocalization.lift_eq h a]
    rfl


theorem differential :
    ∃ D : Differential K, ∀ a : A, D.deriv (algebraMap A K a) = algebraMap A K (d a) := by
  obtain ⟨D,hD⟩ := extension K d hz ho ha hm
  exact ⟨⟨D⟩,hD⟩

end Scalar.FractionDiff
