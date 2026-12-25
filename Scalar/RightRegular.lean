import Scalar.RightConstants

/-! Germs analytic at zero inside the field of right germs. -/
noncomputable section
namespace Scalar.Right
open Filter Set
open scoped Topology Differential

variable {f g : ℝ → ℂ}

theorem smooth (h : AnalyticAt ℝ f 0) : Smooth f :=
  h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds

def analytic (f : ℝ → ℂ) (h : AnalyticAt ℝ f 0) := j (germ f (smooth h))

def At (a : K) (v : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, ∃ h : AnalyticAt ℝ f 0, f 0 = v ∧ analytic f h = a

def Reg (a : K) : Prop := ∃ v, At a v

def X := analytic Complex.ofReal (Complex.ofRealCLM.analyticAt _)

theorem X_at : At X 0 := ⟨_,_,Complex.ofReal_zero,rfl⟩

theorem X_ne : X ≠ 0 := by
  apply j_ne
  rw [ne_eq,germ_zero]
  intro h
  obtain ⟨x,hx,he⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and h).exists
  exact (show (0:ℝ) < x from hx).ne' (Complex.ofReal_eq_zero.mp he)

theorem X_diff : X′ = 1 := by
  unfold X analytic
  rw [j_deriv,d_germ,← map_one j]
  exact congrArg j ((germ_eq (hg := Smooth.const 1)).mpr
    (Eventually.of_forall fun t => by simpa using (hasDerivAt_id' t).ofReal_comp.deriv))

theorem analytic_eq {h : AnalyticAt ℝ f 0} {k : AnalyticAt ℝ g 0} :
    analytic f h = analytic g k ↔ f =ᶠ[U] g :=
  j_injective.eq_iff.trans germ_eq

theorem analytic_mul (h : AnalyticAt ℝ f 0) (k : AnalyticAt ℝ g 0) :
    analytic f h * analytic g k = analytic (f*g) (h.mul k) :=
  (map_mul j _ _).symm

variable {a b : K} {u v : ℂ}

theorem At.ne (ha : At a u) (hu : u ≠ 0) : a ≠ 0 := by
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  apply j_ne
  rw [ne_eq,germ_zero]
  intro he
  obtain ⟨_,h,h'⟩ := (he.and ((hf.continuousAt.eventually_ne hu).filter_mono
    nhdsWithin_le_nhds)).exists
  exact h' h

theorem At.const (c : ℂ) : At (j (cst c)) c :=
  ⟨fun _ => c,analyticAt_const,rfl,rfl⟩

theorem At.zero : At 0 0 := by simpa [show cst 0 = 0 from rfl] using At.const 0
theorem At.one : At 1 1 := by simpa [show cst 1 = 1 from rfl] using At.const 1

theorem At.add (ha : At a u) (hb : At b v) : At (a+b) (u+v) := by
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  obtain ⟨g,hg,rfl,rfl⟩ := hb
  exact ⟨_,hf.add hg,rfl,map_add j (germ _ (smooth hf)) (germ _ (smooth hg))⟩

theorem At.sub (ha : At a u) (hb : At b v) : At (a-b) (u-v) := by
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  obtain ⟨g,hg,rfl,rfl⟩ := hb
  exact ⟨_,hf.sub hg,rfl,map_sub j (germ _ (smooth hf)) (germ _ (smooth hg))⟩

theorem At.mul (ha : At a u) (hb : At b v) : At (a*b) (u*v) := by
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  obtain ⟨g,hg,rfl,rfl⟩ := hb
  exact ⟨_,hf.mul hg,rfl,(analytic_mul hf hg).symm⟩

theorem At.div (ha : At a u) (hb : At b v) (hv : v ≠ 0) : At (a/b) (u/v) := by
  have hne := hb.ne hv
  obtain ⟨f,hf,rfl,rfl⟩ := ha
  obtain ⟨g,hg,rfl,rfl⟩ := hb
  refine ⟨_,hf.div hg hv,rfl,(eq_div_iff hne).mpr ?_⟩
  rw [analytic_mul,analytic_eq]
  filter_upwards [(hg.continuousAt.eventually_ne hv).filter_mono
    (show U ≤ 𝓝 0 from nhdsWithin_le_nhds)] with t ht
  exact div_mul_cancel₀ _ ht

theorem At.nat (n : ℕ) : At (n : K) n := by
  induction n with
  | zero => simpa using At.zero
  | succ n ih => simpa using ih.add At.one

theorem Reg.deriv (ha : Reg a) : Reg a′ := by
  obtain ⟨_,f,hf,rfl,rfl⟩ := ha
  exact ⟨_,_,hf.deriv,rfl,by unfold analytic; rw [j_deriv,d_germ]⟩

theorem Reg.add (ha : Reg a) (hb : Reg b) : Reg (a+b) :=
  ⟨_,ha.choose_spec.add hb.choose_spec⟩
theorem Reg.sub (ha : Reg a) (hb : Reg b) : Reg (a-b) :=
  ⟨_,ha.choose_spec.sub hb.choose_spec⟩
theorem Reg.mul (ha : Reg a) (hb : Reg b) : Reg (a*b) :=
  ⟨_,ha.choose_spec.mul hb.choose_spec⟩

end Scalar.Right
