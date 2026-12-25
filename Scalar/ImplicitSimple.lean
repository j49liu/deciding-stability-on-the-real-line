import Scalar.ImplicitCoordinates

/-! A defining equation with nonzero derivative generates the relations
modulo the exponential remainders. -/
noncomputable section
namespace Scalar.Implicit
variable {x : ℝ} {l : Set R} {P f g : R}

def value (a : R) := fun t => atPoint t a

theorem error_deriv (hl : ∀ a ∈ l, atPoint x a = 0) {u : R} (hu : u ∈ defects l) :
    HasDerivAt (value u) 0 x := by
  have hv := defects_vanish hl
  refine Submodule.span_induction (p := fun a _ => HasDerivAt (value a) 0 x)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a,ha,rfl⟩
    have h := (diff a x).hasDerivAt
    have h' := (h.cexp.sub_const 1).sub h
    simpa only [value,errorTerm,map_sub,map_one,ex_apply,hl a ha,Complex.exp_zero,one_mul,
      sub_self,Pi.sub_def] using! h'
  · unfold value; simpa using! hasDerivAt_const x (0 : ℂ)
  · intro a b _ _ ha hb
    unfold value at ha hb ⊢; simpa [Pi.add_def] using! ha.add hb
  · intro c a ha ih
    unfold value at ih ⊢; simpa [smul_eq_mul, hv a ha, Pi.mul_def] using! ((diff c x).hasDerivAt.mul ih)

theorem Divides.simple (hl : ∀ a ∈ l, atPoint x a = 0)
    (hp : atPoint x P = 0) (hg : atPoint x g = 0)
    (hd : deriv (value g) x ≠ 0) (h : Divides x l P g) : Divides x l g P := by
  obtain ⟨d,c,h1,h2⟩ := h
  refine ⟨c,d,?_,by rw [← neg_sub]; exact (defects l).neg_mem h2⟩
  intro he
  have u := ((diff d x).hasDerivAt.mul (diff g x).hasDerivAt).sub
    ((diff c x).hasDerivAt.mul (diff P x).hasDerivAt)
  have hv := error_deriv hl h2
  unfold value at hv
  simp only [map_sub,map_mul] at hv
  have hr := u.unique hv
  simp only [he,hp,hg,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at hr
  exact mul_ne_zero h1 hd hr

theorem Divides.trans (h : Divides x l P g) (k : Divides x l g f) : Divides x l P f := by
  obtain ⟨d,c,h1,h2⟩ := h
  obtain ⟨a,b,h3,h4⟩ := k
  refine ⟨d*a,b*c,by rw [map_mul]; exact mul_ne_zero h1 h3,?_⟩
  convert (defects l).add_mem ((defects l).mul_mem_left d h4) ((defects l).mul_mem_left b h2)
    using 1
  ring

theorem basic (sc : Schanuel) {F G : Expr} (hF : F.Everywhere) (hG : G.Everywhere)
    (hf : F.eval x = 0) (hg : G.eval x = 0) (hd : deriv G.eval x ≠ 0) :
    ∃ l : Set R, l.Finite ∧ (∀ a ∈ l, atPoint x a = 0) ∧
      Divides x l (term hG) (term hF) ∧ ∀ a ∈ l, Divides x l (term hG) a := by
  obtain ⟨l,P,hl,hlv,hp,h1,h2,h3⟩ := common_factor sc hF hG hf hg
  have hd' : deriv (value (term hG)) x ≠ 0 := by
    have h := (Expr.diff_correct (hG x)).differentiableAt.hasDerivAt.ofReal_comp.deriv
    unfold value
    simpa only [term_eval,h,ne_eq,Complex.ofReal_eq_zero] using! hd
  have h4 := Divides.simple hlv hp (by simp [hg]) hd' h2
  exact ⟨l,hl,hlv,h4.trans h1,fun a ha => h4.trans (h3 a ha)⟩

end Scalar.Implicit
