import Scalar.RightLanguageForms

/-!
# The subfield represented by admissible expressions

Take fractions of analytic functions whose real and imaginary parts
have admissible formulas on a two-sided punctured neighborhood. Equality
of right germs of analytic functions extends to both sides. In particular
a regular fraction has admissible real and imaginary parts, and its
exponential is again represented in the subfield.
-/

noncomputable section
namespace Scalar.Right

open Filter
open scoped Topology

def Represented (z : K) : Prop :=
  ∃ f : ℝ → ℂ, ∃ hf : AnalyticAt ℝ f 0, Form f ∧ analytic f hf = z

namespace Represented

variable {a b : K}

theorem regular (ha : Represented a) : Reg a := by
  obtain ⟨f,hf,_,rfl⟩ := ha
  exact ⟨_,_,hf,rfl,rfl⟩

theorem zero : Represented 0 := ⟨_,analyticAt_const,Form.zero,map_zero j⟩
theorem one : Represented 1 := ⟨_,analyticAt_const,Form.one,map_one j⟩

theorem neg (ha : Represented a) : Represented (-a) := by
  obtain ⟨f,hf,h,rfl⟩ := ha
  exact ⟨_,hf.neg,h.neg,map_neg j (germ _ (smooth hf))⟩

theorem add (ha : Represented a) (hb : Represented b) : Represented (a+b) := by
  obtain ⟨f,hf,h,rfl⟩ := ha
  obtain ⟨g,hg,k,rfl⟩ := hb
  exact ⟨_,hf.add hg,h.add k,map_add j (germ _ (smooth hf)) (germ _ (smooth hg))⟩

theorem mul (ha : Represented a) (hb : Represented b) : Represented (a*b) := by
  obtain ⟨f,hf,h,rfl⟩ := ha
  obtain ⟨g,hg,k,rfl⟩ := hb
  exact ⟨_,hf.mul hg,h.mul k,(analytic_mul hf hg).symm⟩

end Represented

def B₀ : Subfield K where
  carrier := {z | ∃ a b, Represented a ∧ Represented b ∧ b ≠ 0 ∧ z = a/b}
  one_mem' := ⟨1,1,.one,.one,one_ne_zero,by simp⟩
  zero_mem' := ⟨0,1,.zero,.one,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,ha,hb,hn,rfl⟩
    exact ⟨-a,b,ha.neg,hb,hn,by rw [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a,b,ha,hb,hn,rfl⟩
    by_cases h : a = 0
    · exact ⟨0,1,.zero,.one,one_ne_zero,by simp [h]⟩
    exact ⟨b,a,hb,ha,h,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,h1,rfl⟩ ⟨c,d,hc,hd,h2,rfl⟩
    exact ⟨a*d+c*b,b*d,(ha.mul hd).add (hc.mul hb),hb.mul hd,mul_ne_zero h1 h2,
      by field_simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,ha,hb,h1,rfl⟩ ⟨c,d,hc,hd,h2,rfl⟩
    exact ⟨a*c,b*d,ha.mul hc,hb.mul hd,mul_ne_zero h1 h2,div_mul_div_comm _ _ _ _⟩

def B := B₀.toIntermediateField (K := ℚ) (fun _ => by simp)

theorem B_le_M : B ≤ M := by
  rintro _ ⟨a,b,ha,hb,hn,rfl⟩
  exact M.div_mem ha.regular.mem hb.regular.mem

theorem Represented.mem {a : K} (ha : Represented a) : a ∈ B :=
  ⟨a,1,ha,.one,one_ne_zero,by simp⟩

theorem X_mem_B : X ∈ B :=
  Represented.mem ⟨_,_,Form.var,rfl⟩

theorem I_mem_B : j (cst Complex.I) ∈ B :=
  Represented.mem ⟨_,analyticAt_const,Form.I,rfl⟩

private theorem nonvanishing {g : ℝ → ℂ} {hg : AnalyticAt ℝ g 0}
    (h : analytic g hg ≠ 0) : ∀ᶠ t in P, g t ≠ 0 := by
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with he|he
  · exact (h ((analytic_eq (k := (analyticAt_const (v := (0:ℂ))))).mpr
      (he.filter_mono nhdsWithin_le_nhds) |>.trans (map_zero j))).elim
  exact he

theorem form_of_regular {f : ℝ → ℂ} {hf : AnalyticAt ℝ f 0}
    (ha : analytic f hf ∈ B) : Form f := by
  obtain ⟨_,_,⟨u,hu,hu',rfl⟩,⟨v,hv,hv',rfl⟩,hn,he⟩ := ha
  rw [eq_div_iff hn,analytic_mul,analytic_eq] at he
  have hz : ∀ᶠ t in U, (f*v-u) t = 0 :=
    he.mono fun _ h => sub_eq_zero.mpr h
  have hh := ((hf.mul hv).sub hu).frequently_zero_iff_eventually_zero.mp
    (hz.frequently.filter_mono (nhdsGT_le_nhdsNE _))
  apply (hu'.div hv' (nonvanishing hn)).congr
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,nonvanishing hn] with t ht ht'
  exact (div_eq_iff ht').mpr (sub_eq_zero.mp ht).symm

theorem exp_mem_B (a : A) (ha : j a ∈ B) (h : Reg (j a)) : j (Exp a) ∈ B := by
  obtain ⟨_,f,hf,_,he⟩ := h
  have hv := form_of_regular (f := f) (hf := hf) (he.symm ▸ ha)
  have ht := j_injective he
  rw [← ht,exp_germ]
  exact Represented.mem ⟨_,(analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hf,
    hv.exp hf.continuousAt,rfl⟩

theorem admissibleGerm {a : Expr} (ha : a.AnalyticInput)
    (hf : Smooth (fun x => (a.eval x : ℂ))) (h : j (germ _ hf) ∈ B) :
    a.AdmissibleGerm := by
  let f (x : ℝ) := (a.field x : ℂ)
  have hg : AnalyticAt ℝ f 0 := (Complex.ofRealCLM.analyticAt _).comp ha.2
  have he : a.eval =ᶠ[P] a.field := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [Expr.field,ite_eq_right (Set.mem_compl_singleton_iff.mp hx)]
  have ht : analytic f hg = j (germ _ hf) := by
    apply congrArg j
    exact germ_eq.mpr ((he.filter_mono (nhdsGT_le_nhdsNE _)).mono
      fun _ hx => congrArg Complex.ofReal hx.symm)
  have hs := (form_of_regular (ht.symm ▸ h : analytic f hg ∈ B)).1
  exact hs.congr he.symm

end Scalar.Right
