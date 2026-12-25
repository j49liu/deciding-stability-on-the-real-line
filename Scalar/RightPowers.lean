import Scalar.RightResidue
import Scalar.Radicals

/-! The compatible family of rational rescalings of an exponential. -/
noncomputable section
namespace Scalar.Right
open Descent Differential

def coeff : ℂ →+* A where
  toFun := cst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scale (q : ℚ) (a : A) := coeff q * a

@[simp] theorem scale_eval (q : ℚ) (a : A) : j (scale q a) = (q : K) * j a := by
  unfold scale
  rw [map_mul]
  have h : (j.comp coeff) q = (q:K) := map_ratCast _ q
  rw [RingHom.comp_apply] at h
  rw [h]

theorem scale_add (q : ℚ) (a b : A) : scale q (a+b) = scale q a + scale q b :=
  mul_add _ _ _

theorem scale_mul (p q : ℚ) (a : A) : scale p (scale q a) = scale (p*q) a := by
  apply j_injective
  simp [mul_assoc]

@[simp] theorem scale_one (a : A) : scale 1 a = a := by apply j_injective; simp

theorem exp_nat (n : ℕ) (a : A) : j (Exp (scale n a)) = (j (Exp a))^n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [pow_succ,← ih,← map_mul,← exp_add]
    congr 2
    apply j_injective
    simp
    ring

theorem exp_int (m : ℤ) (a : A) : j (Exp (scale m a)) = (j (Exp a))^m := by
  cases m with
  | ofNat n => simpa using exp_nat n a
  | negSucc n =>
    rw [zpow_negSucc,← exp_nat]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,← exp_add]
    have he : scale ((Int.negSucc n : ℤ) : ℚ) a + scale (n+1:ℕ) a = 0 := by
      apply j_injective
      simp; ring
    rw [he,exp_zero,map_one]

def rootArg (a : A) (i : ℕ+) := scale ((i:ℚ)⁻¹) a
def roots (a : A) (i : ℕ+) := j (Exp (rootArg a i))

@[simp] theorem roots_one (a : A) : roots a 1 = j (Exp a) := by simp [roots,rootArg]

theorem compatible (a : A) : Compatible (roots a) := by
  intro i k
  rw [roots,roots,← exp_nat,rootArg,rootArg,scale_mul]
  congr 3
  push_cast
  have h : (k:ℚ) ≠ 0 := by positivity
  field_simp

theorem rad_exp (a : A) (S : IntermediateField ℚ K) (q : ℚ) :
    j (Exp (scale q a)) ∈ rad S (roots a) := by
  let i : ℕ+ := ⟨q.den,q.den_pos⟩
  have h := zpow_mem (gen_mem S (roots a) i) q.num
  rw [roots,← exp_int,rootArg,scale_mul,show (q.num : ℚ) * (i:ℚ)⁻¹ = q from by
    rw [← div_eq_mul_inv]; exact Rat.num_div_den q] at h
  exact h

theorem scale_mem {a : A} {S : IntermediateField ℚ K} (h : j a ∈ S) (q : ℚ) :
    j (scale q a) ∈ S := by
  rw [scale_eval]
  exact S.mul_mem (by simp) h

theorem reg_scale (q : ℚ) {u : K} (h : Reg u) : Reg ((q:K)*u) := by
  have hc : Reg (q:K) := by
    rw [← map_ratCast (j.comp coeff) q]
    exact ⟨_,At.const q⟩
  exact hc.mul h

end Scalar.Right
