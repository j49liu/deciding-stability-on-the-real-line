import Scalar.CompactCertificate

/-! The ring of everywhere regular complex expressions on the real line. -/
noncomputable section

namespace Scalar.Implicit

def RealExpr (f : ℝ → ℝ) : Prop :=
  ∃ a : Expr, a.Everywhere ∧ ∀ t, a.eval t = f t

namespace RealExpr
variable {f g : ℝ → ℝ}

theorem nat (n : ℕ) : RealExpr (fun _ => n) := ⟨.nat n,fun _ => trivial,fun _ => rfl⟩
theorem zero : RealExpr (fun _ => 0) := by simpa using nat 0
theorem one : RealExpr (fun _ => 1) := by simpa using nat 1

theorem add (hf : RealExpr f) (hg : RealExpr g) : RealExpr (fun t => f t + g t) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨.add a b,fun t => ⟨ha t,hb t⟩,fun t => congrArg₂ (· + ·) (ea t) (eb t)⟩

theorem sub (hf : RealExpr f) (hg : RealExpr g) : RealExpr (fun t => f t - g t) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨.sub a b,fun t => ⟨ha t,hb t⟩,fun t => congrArg₂ (· - ·) (ea t) (eb t)⟩

theorem neg (hf : RealExpr f) : RealExpr (fun t => -(f t)) := by simpa using zero.sub hf

theorem mul (hf : RealExpr f) (hg : RealExpr g) : RealExpr (fun t => f t * g t) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨.mul a b,fun t => ⟨ha t,hb t⟩,fun t => congrArg₂ (· * ·) (ea t) (eb t)⟩

theorem div (hf : RealExpr f) (hg : RealExpr g) (h : ∀ t, g t ≠ 0) :
    RealExpr (fun t => f t / g t) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨.div a b,fun t => ⟨ha t,hb t,by rw [eb]; exact h t⟩,
    fun t => congrArg₂ (· / ·) (ea t) (eb t)⟩

theorem int (n : ℤ) : RealExpr (fun _ => n) := by
  cases n with
  | ofNat n => simpa using nat n
  | negSucc n => simpa using (nat (n+1)).neg

theorem rat (q : ℚ) : RealExpr (fun _ => q) := by
  have h := (int q.num).div (nat q.den) (fun _ => by exact_mod_cast q.den_ne_zero)
  simpa [Rat.cast_def] using h

theorem exp (hf : RealExpr f) : RealExpr (fun t => Real.exp (f t)) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨.exp a,ha,fun t => congrArg Real.exp (ea t)⟩

theorem sin (hf : RealExpr f) : RealExpr (fun t => Real.sin (f t)) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨.sin a,ha,fun t => congrArg Real.sin (ea t)⟩

theorem cos (hf : RealExpr f) : RealExpr (fun t => Real.cos (f t)) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨a.cosTerm,fun t => Expr.cosTerm_defined (ha t),
    fun t => (Expr.cosTerm_eval a t).trans (congrArg _ (ea t))⟩

theorem diff (hf : RealExpr f) (x : ℝ) : DifferentiableAt ℝ f x := by
  obtain ⟨a,ha,ea⟩ := hf
  rw [← funext ea]
  exact (Expr.diff_correct (ha x)).differentiableAt

end RealExpr

def Elem (f : ℝ → ℂ) : Prop :=
  RealExpr (fun t => (f t).re) ∧ RealExpr (fun t => (f t).im)

namespace Elem
open Complex
variable {f g : ℝ → ℂ}

theorem real {a : ℝ → ℝ} (h : RealExpr a) : Elem (fun t => (a t : ℂ)) :=
  ⟨h,RealExpr.zero⟩

theorem add (hf : Elem f) (hg : Elem g) : Elem (f + g) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem mul (hf : Elem f) (hg : Elem g) : Elem (f * g) :=
  ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem inv (hf : Elem f) (h : ∀ t, f t ≠ 0) : Elem (fun t => (f t)⁻¹) := by
  have hn : RealExpr (fun t => normSq (f t)) := (hf.1.mul hf.1).add (hf.2.mul hf.2)
  have hne : ∀ t, normSq (f t) ≠ 0 := fun t => by simp [h t]
  simpa [Elem,Complex.inv_re,Complex.inv_im,div_eq_mul_inv] using
    And.intro (hf.1.div hn hne) (hf.2.neg.div hn hne)

theorem scalar {z : ℂ} (h : z ∈ GaussQ) : Elem (fun _ => z) := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = I := hx
    exact ⟨RealExpr.zero,RealExpr.one⟩
  | algebraMap q => simpa using real (RealExpr.rat q)
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv x _ ha =>
    by_cases hx : x = 0
    · simp only [hx,inv_zero]; exact ⟨RealExpr.zero,RealExpr.zero⟩
    exact ha.inv fun _ => hx

theorem exp (hf : Elem f) : Elem (fun t => Complex.exp (f t)) := by
  simp only [Elem, Complex.exp_re, Complex.exp_im]
  exact ⟨hf.1.exp.mul hf.2.cos,hf.1.exp.mul hf.2.sin⟩

end Elem

def elementary : Subalgebra GaussQ (ℝ → ℂ) where
  carrier := {f | Elem f}
  add_mem' := fun h k => Elem.add h k
  mul_mem' := fun h k => Elem.mul h k
  zero_mem' := Elem.scalar GaussQ.zero_mem
  one_mem' := Elem.scalar GaussQ.one_mem
  algebraMap_mem' z := Elem.scalar z.property

abbrev R := ↥elementary

def atPoint (x : ℝ) : R →ₐ[GaussQ] ℂ :=
  (Pi.evalAlgHom GaussQ (fun _ : ℝ => ℂ) x).comp elementary.val

def ex (f : R) : R := ⟨fun t => Complex.exp (f.val t),Elem.exp f.property⟩

@[simp] theorem ex_apply (f : R) (x : ℝ) : atPoint x (ex f) = Complex.exp (atPoint x f) := rfl

theorem diff (f : R) (x : ℝ) : DifferentiableAt ℝ (fun t => atPoint t f) x := by
  have hf : Elem f.val := f.property
  have h := ((Complex.differentiable_ofReal _).comp x (hf.1.diff x)).add (((Complex.differentiable_ofReal _).comp x (hf.2.diff x)).mul_const Complex.I)
  change DifferentiableAt ℝ (fun t => ((f.val t).re : ℂ) + ((f.val t).im : ℂ) * Complex.I) x at h
  simpa only [Complex.re_add_im] using! h


theorem ext {a b : R} (h : ∀ t, atPoint t a = atPoint t b) : a = b :=
  Subtype.ext (funext h)

theorem ex_add (a b : R) : ex (a+b) = ex a * ex b := by
  apply ext
  intro t
  simp [Complex.exp_add]

theorem ex_neg (a : R) : ex a * ex (-a) = 1 := by
  apply ext
  intro t
  simp [← Complex.exp_add]

def real (f : ℝ → ℝ) (h : RealExpr f) : R := ⟨_,Elem.real h⟩

def X := real id ⟨.var,fun _ => trivial,fun _ => rfl⟩

def term {a : Expr} (h : a.Everywhere) := real a.eval ⟨a,h,fun _ => rfl⟩

@[simp] theorem term_eval {a : Expr} (h : a.Everywhere) (t : ℝ) :
    atPoint t (term h) = a.eval t := rfl

def imag : GaussQ := ⟨Complex.I,IntermediateField.subset_adjoin ℚ _ rfl⟩

@[simp] theorem imag_eval (t : ℝ) :
    atPoint t (algebraMap GaussQ R imag) = Complex.I := rfl

instance : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ GaussQ)

instance : IsScalarTower ℚ GaussQ R :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end Scalar.Implicit
