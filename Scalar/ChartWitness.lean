import Scalar.ChartSound

/-!
# Simultaneous certificates for all faces of a germ

One raw formula suffices for every face. Only the face formula and
its regularity guards can depend on which coordinates vanish. The
Euler rule uses two analytic inputs, the numerator and the quantity
that determines the missing values.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter
open scoped Topology Tubes

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b z u v : MExpr} {f g : Fn d n}
  {i : Fin n} {m : ℕ} {p q r : List MExpr} {T : Identities}

structure Witness (T : Identities) (c : Ang d) (f : Fn d n) : Prop where
  analytic : AnalyticAt ℝ f (c,0)
  certificate : ∃ a, Evaluates c [] a f ∧ ∀ s, ∃ b gs,
    Valid T (d,n,s,a,b,gs) ∧ Guards c gs

theorem valid_of_step {x : Step} (h : rule T x) (hv : ∀ v ∈ x.1, Valid T v) : Valid T x.2 :=
  Derivation.step h hv

namespace Witness

theorem congr (h : Witness T c f) (he : f =ᶠ[𝓝 (c,0)] g) : Witness T c g := by
  obtain ⟨a,ha,hc⟩ := h.certificate
  exact ⟨h.analytic.congr he,a,ha.congr he,hc⟩

theorem coefficient (ha : a.Defined (aenv c)) :
    Witness T c (fun p : Dom d n => a.eval (aenv p.1)) := by
  refine ⟨(coeff_analytic ha).comp_of_eq analyticAt_fst rfl,trim d a,coeff_eval [] ha,?_⟩
  intro s
  exact ⟨trim d a,[a],valid_of_step (x := leaf ((d,n,s),a))
    (Or.inl ⟨_,trivial,rfl⟩) (by simp [leaf]),by simp [ha]⟩

theorem coordinate (i : Fin n) : Witness T c (coord d i) := by
  refine ⟨analytic_coord i,slot d i,Evaluates.coord i,?_⟩
  intro s
  exact ⟨slot d i,[],valid_of_step (x := input ((d,n,s),i.val))
    (Or.inr (Or.inl ⟨_,i.isLt,rfl⟩)) (by simp [input]),guards_nil⟩

theorem binary (k : ℕ) (h : Witness T c f) (h' : Witness T c g) :
    Witness T c (op₂ k f g) := by
  obtain ⟨a,ha,hh⟩ := h.certificate
  obtain ⟨u,hu,hv⟩ := h'.certificate
  refine ⟨analytic₂ k h.analytic h'.analytic,two k a u,ha.binary k hu,?_⟩
  intro s
  obtain ⟨b,p,hp,hp'⟩ := hh s
  obtain ⟨v,q,hq,hq'⟩ := hv s
  refine ⟨two k b v,p++q,?_,guards_append.mpr ⟨hp',hq'⟩⟩
  exact valid_of_step (x := Face.binary (((d,n,s),k),(a,b,p),u,v,q))
    (Or.inr (Or.inr (Or.inl ⟨_,trivial,rfl⟩))) (by simp [Face.binary,item,hp,hq])

theorem unary (k : ℕ) (h : Witness T c f) : Witness T c (op₁ k f) := by
  obtain ⟨a,ha,hh⟩ := h.certificate
  refine ⟨analytic₁ k h.analytic,one k a,ha.unary k,?_⟩
  intro s
  obtain ⟨b,p,hp,hp'⟩ := hh s
  exact ⟨one k b,p,valid_of_step (x := Face.unary (((d,n,s),k),a,b,p))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,trivial,rfl⟩)))) (by simp [Face.unary,item,hp]),hp'⟩

theorem inv (h : Witness T c f) (hn : f (c,0) ≠ 0) : Witness T c f⁻¹ := by
  obtain ⟨a,ha,hh⟩ := h.certificate
  obtain ⟨z,q,hq,hq'⟩ := hh (List.range n)
  have hc := (hq.correct.get hq' h.analytic ha).center
  have hz : (recip z).Defined (aenv c) := ⟨trivial,hc.1,hc.2 ▸ hn⟩
  refine ⟨h.analytic.inv hn,recip a,ha.inverse h.analytic hn,?_⟩
  intro s
  obtain ⟨b,p,hp,hp'⟩ := hh s
  refine ⟨recip b,recip z :: (p++q),?_,by simp [hz,hp',hq']⟩
  exact valid_of_step (x := Face.inverse (((d,n,s),a,b,p),z,q))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,trivial,rfl⟩)))))
    (by simp [Face.inverse,item,hp,hq])

theorem compose (w : Rows) {f : Fn d w.length} (h : Witness T c f) :
    Witness T c (f ∘ (transform w : Dom d n → _)) := by
  obtain ⟨a,ha,hh⟩ := h.certificate
  obtain ⟨b,p,hp,hp'⟩ := hh (masked n [] w)
  have hb := hp.correct.get hp' h.analytic ha
  refine ⟨h.analytic.comp_of_eq (transform_analytic _ _) (by simp [transform]),
    pull d w b,pull_eval w hb,?_⟩
  intro s
  obtain ⟨v,q,hq,hq'⟩ := hh (masked n s w)
  refine ⟨pull d w v,p++q,?_,guards_append.mpr ⟨hp',hq'⟩⟩
  exact valid_of_step (x := Face.compose (((d,n,s),w),(a,b,p),v,q))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,trivial,rfl⟩))))))
    (by simp [Face.compose,item,hp,hq])

theorem remove (hg : AnalyticAt ℝ g (c,0)) (i : Fin n) (hm : 0 < m)
    (h : Witness T c (coord d i * g)) (h' : Witness T c (euler i m g)) :
    Witness T c g := by
  obtain ⟨a,ha,hh⟩ := h.certificate
  obtain ⟨u,hu,hv⟩ := h'.certificate
  obtain ⟨z,q,hq,hq'⟩ := hh [i.val]
  have hz := hq.correct.get hq' h.analytic ha
  have hz' : T.test (clip d n [i.val] z) := by
    apply T.of_face (c := c)
    filter_upwards [hz] with y hy hmask
    have h₀ : y.2 i = 0 := by simpa using hmask i
    simpa only [Pi.mul_apply,coord,h₀,zero_mul,Pi.zero_apply] using hy hmask
  have hdiv := quotient ha (by simp)
  have he : T.test (clip d n [] (testExpr d n i m (.div a (slot d i)) u)) := by
    apply T.of_face (c := c)
    simpa only [sub_self] using test_eval hg hdiv hu i m
  refine ⟨hg,_,hdiv,?_⟩
  intro s
  obtain ⟨b,p,hp,hp'⟩ := hh s
  obtain ⟨v,r,hr,hr'⟩ := hv s
  let x : Removal := (((d,n,s),i.val,m),((a,b,p),z,q),u,v,r)
  have hcheck : checked T x := ⟨i.isLt,hm,hz',he⟩
  refine ⟨output d i m s b v,p++q++r,?_,by simp [hp',hq',hr']⟩
  exact valid_of_step (x := Face.remove x)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,hcheck,rfl⟩))))))
    (by simp [Face.remove,item,x,hp,hq,hr])

theorem add (h : Witness T c f) (h' : Witness T c g) : Witness T c (f+g) := h.binary 0 h'
theorem sub (h : Witness T c f) (h' : Witness T c g) : Witness T c (f-g) := h.binary 1 h'
theorem mul (h : Witness T c f) (h' : Witness T c g) : Witness T c (f*g) := h.binary 2 h'
theorem sin (h : Witness T c f) : Witness T c (fun y => Real.sin (f y)) := h.unary 0
theorem cos (h : Witness T c f) : Witness T c (fun y => Real.cos (f y)) := h.unary 1
theorem exp (h : Witness T c f) : Witness T c (fun y => Real.exp (f y)) := h.unary 2

end Witness
end Scalar.Tail.Asymptotic.Face
