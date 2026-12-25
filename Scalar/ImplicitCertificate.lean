import Scalar.ImplicitSquares

/-! Converting the identity to the real input grammar. -/
noncomputable section
namespace Scalar.Implicit
open Filter
open scoped Topology

theorem represent (f : R) (x : ℝ) :
    ∃ a, Certificate.Regular a x ∧ ∀ t, Certificate.value a t = atPoint t f := by
  have hf : Elem f.val := f.property
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hf
  exact ⟨(a,b),⟨ha x,hb x⟩,fun t => by
    simp only [Certificate.value,ea,eb,Complex.re_add_im]; rfl⟩

theorem quotient (f d : R) {x : ℝ} (hd : atPoint x d ≠ 0) :
    ∃ a, Certificate.Regular a x ∧ ∀ t, Certificate.value a t = atPoint t f / atPoint t d := by
  have hf : Elem f.val := f.property
  have hg : Elem d.val := d.property
  obtain ⟨a,ha,ea⟩ := (hf.1.mul hg.1).add (hf.2.mul hg.2)
  obtain ⟨b,hb,eb⟩ := (hf.2.mul hg.1).sub (hf.1.mul hg.2)
  have hn : RealExpr (fun t => Complex.normSq (atPoint t d)) :=
    (hg.1.mul hg.1).add (hg.2.mul hg.2)
  obtain ⟨c,hc,ec⟩ := hn
  have hne : c.eval x ≠ 0 := by simp [ec, hd]
  refine ⟨(.div a c,.div b c),⟨⟨ha x,hc x,hne⟩,⟨hb x,hc x,hne⟩⟩,?_⟩
  intro t
  apply Complex.ext <;>
    simp only [Certificate.value,Expr.eval,ea,eb,ec,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.div_re,Complex.div_im,mul_zero,mul_one,sub_zero,zero_add,
      add_zero,add_div,sub_div] <;> rfl

theorem certificate (sc : Schanuel) : ImplicitCertificates := by
  intro F G hF hG x hg hd hf
  obtain ⟨n,a,ha,d,c,r,hne,hr,he⟩ := squares sc hF hG hf hg hd
  choose L hL eL using fun i => represent (a i) x
  choose w hw ew using fun i => quotient (r i) d hne
  obtain ⟨u,hu,eu⟩ := quotient c d hne
  refine ⟨n,L,w,u.1,hu.1,fun i => ⟨hL i,hw i,(eL i x).trans (ha i),
    by simp [ew,hr]⟩,?_⟩
  filter_upwards [(diff d x).continuousAt.eventually_ne hne] with t ht
  have ht' : atPoint t d ≠ 0 := ht
  have h := congrArg (atPoint t) he
  simp only [map_mul,map_add,map_sum,term_eval,square_eval,errorTerm,map_sub,map_one,ex_apply] at h
  have h' := congrArg (fun v => (v / atPoint t d).re) h
  have norm (y : ℝ) : ‖(y : ℂ)‖ ^ 2 = y ^ 2 := by simp
  have eq (b c : ℂ) : b * c / atPoint t d = b / atPoint t d * c := by ring
  have hu' : u.1.eval t = (atPoint t c / atPoint t d).re := by
    rw [← eu]
    simp [Certificate.value]
  rw [hu']
  simp only [eL,ew]
  rw [mul_div_cancel_left₀ _ ht',add_div,Finset.sum_div] at h'
  simp only [eq,Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,← Complex.ofReal_pow,norm] at h'
  exact h'

end Scalar.Implicit

theorem Scalar.Schanuel.implicitCertificates (sc : Scalar.Schanuel) :
    Scalar.ImplicitCertificates := Scalar.Implicit.certificate sc
