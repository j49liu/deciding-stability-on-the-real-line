import Scalar.ImplicitPlan
import Scalar.Principal

/-! Clearing denominators modulo second-order errors. -/
noncomputable section
namespace Scalar.Implicit

variable {x : ℝ} {B : Alg} {I : Ideal R} {f g : R}

def Fraction (x : ℝ) (B : Alg) (I : Ideal R) (f : R) : Prop :=
  ∃ d ∈ B, ∃ c ∈ B, atPoint x d ≠ 0 ∧ d * f - c ∈ I

theorem Fraction.of_mem (h : f ∈ B) : Fraction x B I f :=
  ⟨1,B.one_mem,f,h,by simp,by simp⟩

theorem Fraction.of_ideal (h : f ∈ I) : Fraction x B I f :=
  ⟨1,B.one_mem,0,B.zero_mem,by simp,by simpa⟩

theorem Fraction.add (h : Fraction x B I f) (k : Fraction x B I g) : Fraction x B I (f+g) := by
  obtain ⟨a,ha,b,hb,h1,h2⟩ := h
  obtain ⟨c,hc,d,hd,h3,h4⟩ := k
  refine ⟨a*c,B.mul_mem ha hc,b*c+d*a,B.add_mem (B.mul_mem hb hc) (B.mul_mem hd ha),
    by rw [map_mul]; exact mul_ne_zero h1 h3,?_⟩
  convert I.add_mem (I.mul_mem_left c h2) (I.mul_mem_left a h4) using 1
  ring

theorem Fraction.mul (h : Fraction x B I f) (k : Fraction x B I g) : Fraction x B I (f*g) := by
  obtain ⟨a,ha,b,hb,h1,h2⟩ := h
  obtain ⟨c,hc,d,hd,h3,h4⟩ := k
  refine ⟨a*c,B.mul_mem ha hc,b*d,B.mul_mem hb hd,
    by rw [map_mul]; exact mul_ne_zero h1 h3,?_⟩
  convert I.add_mem (I.mul_mem_left (c*g) h2) (I.mul_mem_left b h4) using 1
  ring

def fractions (x : ℝ) (B : Alg) (I : Ideal R) : Alg where
  carrier := {f | Fraction x B I f}
  add_mem' := fun h k => Fraction.add h k
  mul_mem' := fun h k => Fraction.mul h k
  zero_mem' := Fraction.of_mem B.zero_mem
  one_mem' := Fraction.of_mem B.one_mem
  algebraMap_mem' z := Fraction.of_mem (B.algebraMap_mem z)

def Vanish (x : ℝ) (I : Ideal R) : Prop := ∀ a ∈ I, atPoint x a = 0

theorem fractions_closed (h : Vanish x I) (hX : X ∈ B) : Closed x (fractions x B I) := by
  refine ⟨Fraction.of_mem hX,?_⟩
  rintro f g z ⟨a,ha,b,hb,h1,h2⟩ ⟨c,hc,d,hd,h3,h4⟩ hg he
  have hd' := h _ h4
  rw [map_sub, map_mul,sub_eq_zero] at hd'
  refine ⟨a*d,B.mul_mem ha hd,b*c,B.mul_mem hb hc,
    by rw [map_mul,← hd']; exact mul_ne_zero h1 (mul_ne_zero h3 hg),?_⟩
  rw [← he] at h2
  convert I.sub_mem (I.mul_mem_left c h2) (I.mul_mem_left (a*z) h4) using 1
  ring

/-- Every vanishing fraction is a multiple of P modulo the errors. -/
theorem fractions_principal (v : Vanish x I) {ι : Type} [Fintype ι] (z : ι → R)
    (h : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg GaussQ (IntermediateField.adjoin GaussQ
      (Set.range (atPoint x ∘ z))) + 1) :
    ∃ P : R, atPoint x P = 0 ∧
      ∀ f ∈ fractions x (Algebra.adjoin GaussQ (Set.range z)) I, atPoint x f = 0 →
      ∃ d c : R, atPoint x d ≠ 0 ∧ d * f - c * P ∈ I := by
  obtain ⟨P,hP,hp⟩ := principal _ z h
  refine ⟨P,hP,?_⟩
  rintro f ⟨d,_,c,hc,h1,h2⟩ hf
  have hc' := v _ h2
  rw [map_sub,map_mul,hf,mul_zero,zero_sub,neg_eq_zero] at hc'
  obtain ⟨a,b,ha,he⟩ := hp c hc hc'
  refine ⟨a*d,b,by rw [map_mul]; exact mul_ne_zero ha h1,?_⟩
  rw [mul_assoc,← he,← mul_sub]
  exact I.mul_mem_left _ h2

end Scalar.Implicit
