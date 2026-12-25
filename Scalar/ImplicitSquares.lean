import Scalar.ImplicitSimple

/-! A single sum of squares records all the vanishing constraints. -/
noncomputable section
namespace Scalar.Implicit

open scoped ComplexConjugate

def conjugate (a : R) : R :=
  ⟨fun t => conj (a.val t),by
    have ha : Elem a.val := a.property
    exact ⟨ha.1,ha.2.neg⟩⟩

@[simp] theorem conj_eval (a : R) (t : ℝ) :
    atPoint t (conjugate a) = conj (atPoint t a) := rfl

def square (a : R) := conjugate a * a

@[simp] theorem square_eval (a : R) (t : ℝ) :
    atPoint t (square a) = (‖atPoint t a‖ : ℂ)^2 := by
  rw [square,map_mul,conj_eval,mul_comm,Complex.mul_conj']

variable {x : ℝ} {n : ℕ} {a : Fin n → R} {g f h : R}

def Weighted (x : ℝ) (a : Fin n → R) (g f : R) : Prop :=
  ∃ (d c : R) (r : Fin n → R), atPoint x d ≠ 0 ∧ (∀ i, atPoint x (r i) = 0) ∧
    d * f = c * g + ∑ i, r i * errorTerm (a i)

theorem Divides.square (h : Divides x (Set.range a) g f) (hf : atPoint x f = 0) :
    Weighted x a g (Implicit.square f) := by
  obtain ⟨d,c,h1,h2⟩ := h
  rw [defects,← Set.range_comp] at h2
  obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp h2
  refine ⟨d,conjugate f * c,fun i => conjugate f * r i,h1,fun i => by simp [hf],?_⟩
  simp only [Function.comp_apply] at hr
  simp only [mul_assoc (conjugate f),← Finset.mul_sum,hr,Implicit.square]
  ring

theorem Weighted.add (u : Weighted x a g f) (v : Weighted x a g h) : Weighted x a g (f+h) := by
  obtain ⟨d,c,r,hd,hr,h1⟩ := u
  obtain ⟨b,k,s,hb,hs,h2⟩ := v
  refine ⟨d*b,b*c+d*k,fun i => b*r i + d*s i,by rw [map_mul]; exact mul_ne_zero hd hb,
    fun i => by simp [hr,hs],?_⟩
  simp only [add_mul, mul_assoc b, mul_assoc d, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination b * h1 + d * h2

theorem Weighted.sum (u : ∀ i, Weighted x a g (square (a i))) (s : Finset (Fin n)) :
    Weighted x a g (∑ i ∈ s, square (a i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨1,0,fun _ => 0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (u i).add ih

theorem squares (sc : Schanuel) {F G : Expr} (hF : F.Everywhere) (hG : G.Everywhere)
    (hf : F.eval x = 0) (hg : G.eval x = 0) (hd : deriv G.eval x ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → R), (∀ i, atPoint x (a i) = 0) ∧
      Weighted x a (term hG) (square (term hF) + ∑ i, square (a i)) := by
  classical
  obtain ⟨l,hl,hlv,h1,h2⟩ := basic sc hF hG hf hg hd
  let := hl.fintype
  let e := (Fintype.equivFin l).symm
  let a := Subtype.val ∘ e
  have ha (i) : a i ∈ l := (e i).property
  have he : l = Set.range a := by
    ext y
    exact ⟨fun hy => ⟨e.symm ⟨y,hy⟩,by simp [a]⟩,by rintro ⟨i,rfl⟩; exact ha i⟩
  rw [he] at h1
  have h3 (i) : Divides x (Set.range a) (term hG) (a i) := he ▸ h2 _ (ha i)
  exact ⟨_,a,fun i => hlv _ (ha i),(h1.square (by simp [hf])).add
    (Weighted.sum (fun i => (h3 i).square (hlv _ (ha i))) _)⟩

end Scalar.Implicit
