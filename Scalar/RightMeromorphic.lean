import Scalar.RightRegular

/-! The differential subfield of meromorphic germs at the origin. -/
noncomputable section
namespace Scalar.Right
open Filter Differential
open scoped Topology

instance : CharZero K := charZero_of_injective_algebraMap j_injective

local instance (priority := high) : Algebra ℤ K := Ring.toIntAlgebra K

theorem reg_one : Reg 1 := ⟨_,At.one⟩
theorem reg_zero : Reg 0 := ⟨_,At.zero⟩

def M₀ : Subfield K where
  carrier := {z | ∃ a b, Reg a ∧ Reg b ∧ b ≠ 0 ∧ z = a/b}
  one_mem' := ⟨1,1,reg_one,reg_one,one_ne_zero,by simp⟩
  zero_mem' := ⟨0,1,reg_zero,reg_one,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,ha,hb,hn,rfl⟩
    exact ⟨0-a,b,reg_zero.sub ha,hb,hn,by rw [zero_sub,neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a,b,ha,hb,hn,rfl⟩
    by_cases h : a = 0
    · exact ⟨0,1,reg_zero,reg_one,one_ne_zero,by simp [h]⟩
    exact ⟨b,a,hb,ha,h,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,h1,rfl⟩ ⟨c,d,hc,hd,h2,rfl⟩
    exact ⟨a*d+c*b,b*d,(ha.mul hd).add (hc.mul hb),hb.mul hd,
      mul_ne_zero h1 h2,by field_simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,ha,hb,h1,rfl⟩ ⟨c,d,hc,hd,h2,rfl⟩
    exact ⟨a*c,b*d,ha.mul hc,hb.mul hd,mul_ne_zero h1 h2,div_mul_div_comm _ _ _ _⟩

def M := M₀.toIntermediateField (K := ℚ) (fun q => by
  simp)

variable {a b : K}

theorem Reg.mem (h : Reg a) : a ∈ M := ⟨a,1,h,reg_one,one_ne_zero,by simp⟩

theorem M_diff (a : K) (ha : a ∈ M) : a′ ∈ M := by
  obtain ⟨a,b,ha,hb,hn,rfl⟩ := ha
  rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact M.mul_mem (M.pow_mem (M.inv_mem hb.mem) 2) ((hb.mul ha.deriv).sub (ha.mul hb.deriv)).mem

theorem M_const (a : K) (h : a′ = 0) : a ∈ M := by
  obtain ⟨c,rfl⟩ := constants a h
  exact Reg.mem ⟨_,At.const c⟩

theorem factor (h : Reg a) (ha : a ≠ 0) :
    ∃ (n : ℕ) (b : K) (c : ℂ), At b c ∧ c ≠ 0 ∧ a = X ^ n * b := by
  obtain ⟨_,f,hf,rfl,rfl⟩ := h
  have hn : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), f t = 0 := by
    intro he
    exact ha ((analytic_eq (k := (analyticAt_const (v := (0:ℂ))))).mpr
      (he.filter_mono nhdsWithin_le_nhds) |>.trans (map_zero j))
  obtain ⟨n,g,hg,hne,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  refine ⟨n,analytic g hg,g 0,⟨g,hg,rfl,rfl⟩,hne,?_⟩
  have han (k : ℕ) : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)^k) 0 := (Complex.ofRealCLM.analyticAt 0).pow k
  have hpow : X ^ n = analytic (fun x : ℝ => (x : ℂ)^n)
      (han n) := by
    clear he
    induction n with
    | zero =>
      simp only [pow_zero]
      exact (map_one j).symm
    | succ n ih =>
      rw [pow_succ,ih]
      unfold X
      erw [analytic_mul,analytic_eq]
      exact Eventually.of_forall fun t => (pow_succ (t:ℂ) n).symm
  rw [hpow,analytic_mul,analytic_eq]
  filter_upwards [he.filter_mono (show U ≤ 𝓝 0 from nhdsWithin_le_nhds)] with t ht
  simpa [Complex.real_smul] using ht

end Scalar.Right
