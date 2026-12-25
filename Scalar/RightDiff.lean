import Scalar.RightGerms
import Scalar.FractionDiff

/-! Ordinary differentiation induces a derivation on the field of right germs. -/
noncomputable section
namespace Scalar.Right

open Filter Set
open scoped Topology Differential

def d (a : A) : A := germ _ (cases a).choose_spec.choose.derivative

variable {f g : ℝ → ℂ}

theorem d_germ (hf : Smooth f) : d (germ f hf) = germ _ hf.derivative := by
  have h := (cases (germ f hf)).choose_spec.choose_spec
  exact germ_eq.mpr ((near (germ_eq.mp h.symm)).mono fun _ he => EventuallyEq.deriv_eq he)

theorem d_cst (c : ℂ) : d (cst c) = 0 := by
  unfold cst
  rw [d_germ,germ_zero]
  simp

theorem d_add (a b : A) : d (a+b) = d a + d b := by
  obtain ⟨f,hf,rfl⟩ := cases a
  obtain ⟨g,hg,rfl⟩ := cases b
  rw [show germ f hf + germ g hg = germ _ (hf.add hg) from rfl,d_germ,d_germ,d_germ]
  apply (germ_eq (hg := hf.derivative.add hg.derivative)).mpr
  exact (hf.and hg).mono fun t h => deriv_add h.1.differentiableAt h.2.differentiableAt

theorem d_mul (a b : A) : d (a*b) = a * d b + b * d a := by
  obtain ⟨f,hf,rfl⟩ := cases a
  obtain ⟨g,hg,rfl⟩ := cases b
  rw [show germ f hf * germ g hg = germ _ (hf.mul hg) from rfl,d_germ,d_germ,d_germ]
  apply (germ_eq (hg := (hf.mul hg.derivative).add (hg.mul hf.derivative))).mpr
  filter_upwards [hf,hg] with t h k
  simp only [deriv_mul h.differentiableAt k.differentiableAt,Pi.add_apply,Pi.mul_apply]
  ring

private theorem extend : ∃ D : Differential K, ∀ a : A, D.deriv (j a) = j (d a) :=
  FractionDiff.differential K d (d_cst 0) (d_cst 1) d_add d_mul

instance : Differential K := extend.choose

@[simp] theorem j_deriv (a : A) : (j a)′ = j (d a) := extend.choose_spec a

def Exp (a : A) := germ _ (cases a).choose_spec.choose.exp

theorem exp_germ (hf : Smooth f) : Exp (germ f hf) = germ _ hf.exp := by
  have h := (cases (germ f hf)).choose_spec.choose_spec
  exact germ_eq.mpr ((germ_eq.mp h.symm).mono fun _ he => congrArg Complex.exp he)

theorem exp_add (a b : A) : Exp (a+b) = Exp a * Exp b := by
  obtain ⟨f,hf,rfl⟩ := cases a
  obtain ⟨g,hg,rfl⟩ := cases b
  rw [show germ f hf + germ g hg = germ _ (hf.add hg) from rfl,exp_germ,exp_germ,exp_germ]
  apply (germ_eq (hg := hf.exp.mul hg.exp)).mpr
  exact Eventually.of_forall fun _ => Complex.exp_add _ _

@[simp] theorem exp_zero : Exp 0 = 1 := by
  rw [show (0 : A) = germ _ (Smooth.const 0) from rfl,exp_germ]
  exact (germ_eq (hg := Smooth.const 1)).mpr (Eventually.of_forall fun _ => Complex.exp_zero)

@[simp] theorem exp_ne (a : A) : Exp a ≠ 0 := by
  have h : Exp a * Exp (-a) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  exact left_ne_zero_of_mul_eq_one h

theorem d_exp (a : A) : d (Exp a) = Exp a * d a := by
  obtain ⟨f,hf,rfl⟩ := cases a
  rw [exp_germ,d_germ,d_germ]
  exact (germ_eq (hg := hf.exp.mul hf.derivative)).mpr
    (hf.mono fun t ht => ht.differentiableAt.hasDerivAt.cexp.deriv)

theorem exp_deriv (a : A) : (j (Exp a))′ = j (Exp a) * (j a)′ := by
  rw [j_deriv,d_exp,map_mul,j_deriv]

end Scalar.Right
