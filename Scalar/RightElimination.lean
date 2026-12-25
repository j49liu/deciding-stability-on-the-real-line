import Scalar.RightTower

/-! The algebraic case and the inductive elimination rule. -/
noncomputable section
namespace Scalar.Right
open Differential Descent

local instance (priority := high) : Algebra ℤ K := Ring.toIntAlgebra K

def ExpClosed (B : Fld) := ∀ a : A, j a ∈ B → Reg (j a) → j (Exp a) ∈ B

variable {B S E : Fld} {a : A}

theorem Tower.algebraic (t : Tower B S E) (hb : ExpClosed B)
    (ha : j a ∈ S) (ht : IsAlgebraic E (j (Exp a))) : j (Exp a) ∈ S := by
  have hae := t.sub ha
  obtain ⟨n,b,hn,hm,hne,he⟩ := alg_log E t.diff (j_exp_ne a)
    (t.diff _ hae) (exp_deriv a) ht
  have hd : ((n:K) * j a)′ = Differential.logDeriv b := by
    rw [he,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  obtain ⟨z,hz,hze,hr⟩ := t.drop _ (E.mul_mem (E.natCast_mem _) hae) _ hm hne hd
  let w := scale ((n : ℚ)⁻¹) z
  have hw : j w ∈ S := scale_mem hz _
  have hw' : j (Exp w) ∈ S := hze _
  have hreg : Reg (j (a-w)) := by
    have h := reg_scale ((n:ℚ)⁻¹) hr
    rw [map_sub,show j w = _ from scale_eval _ _]
    have hn' : (n:K) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_sub, Rat.cast_inv, Rat.cast_natCast,inv_mul_cancel_left₀ hn'] at h
    simpa using h
  have hsm : j (a-w) ∈ S := by rw [map_sub]; exact S.sub_mem ha hw
  have he' := hb _ (t.inter _ hsm hreg.mem) hreg
  simpa only [← map_mul,← exp_add,sub_add_cancel] using S.mul_mem (t.small he') hw'

/-- A list of already processed subexpressions can be extended without
losing any previously available element. -/
def Built (B : Fld) (P : Fld → Prop) :=
  ∃ S E, Tower B S E ∧ P S

def Persistent (P : Fld → Prop) := ∀ ⦃S T : Fld⦄, S ≤ T → P S → P T

variable {P Q : Fld → Prop}

theorem Built.init (h : B ≤ M) : Built B (fun _ => True) :=
  ⟨B,M,Tower.init h,trivial⟩

theorem Built.imp (h : Built B P) (f : ∀ S, B ≤ S → P S → Q S) : Built B Q := by
  obtain ⟨S,E,t,h⟩ := h
  exact ⟨S,E,t,f S t.small h⟩

theorem Persistent.and_mem (hp : Persistent P) (a : K) :
    Persistent (fun S => P S ∧ a ∈ S) :=
  fun _ _ h h' => ⟨hp h h'.1,h h'.2⟩

theorem Built.exp (h : Built B P) (hb : ExpClosed B) (hp : Persistent P)
    (ha : ∀ S, B ≤ S → P S → j a ∈ S) :
    Built B (fun S => P S ∧ j (Exp a) ∈ S) := by
  obtain ⟨S,E,t,h⟩ := h
  have hv := ha _ t.small h
  by_cases ht : IsAlgebraic E (j (Exp a))
  · exact ⟨S,E,t,h,t.algebraic hb hv ht⟩
  · exact ⟨_,_,t.extend hv ht,hp (base_le _ _) h,by simpa using gen_mem S (roots a) 1⟩

end Scalar.Right
