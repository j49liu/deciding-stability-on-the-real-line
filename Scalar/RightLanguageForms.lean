import Scalar.RightResidue
import Scalar.AnalyticAdmissible
import Scalar.CompactDerivative

/-!
# Two-sided admissible formulas for complex functions

We record separate real and imaginary expressions. Division uses the
squared norm of the denominator, and exponentiation requires the two
components of its argument to be bounded near zero.
-/

noncomputable section
namespace Scalar.Right

open Filter
open scoped Topology

abbrev P := 𝓝[≠] (0:ℝ)

def RealForm (f : ℝ → ℝ) := ∃ a : Expr, a.Admissible ∧ f =ᶠ[P] a.eval

namespace RealForm

variable {f g : ℝ → ℝ}

theorem congr (h : RealForm f) (he : f =ᶠ[P] g) : RealForm g := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,he.symm.trans h⟩

theorem zero : RealForm (fun _ => 0) := ⟨.nat 0,.nat 0,by simp [Expr.eval]⟩
theorem one : RealForm (fun _ => 1) := ⟨.nat 1,.nat 1,by simp [Expr.eval]⟩
theorem var : RealForm (fun x => x) := ⟨.var,.var,EventuallyEq.rfl⟩

theorem add (hf : RealForm f) (hg : RealForm g) : RealForm (fun x => f x + g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨_,ha.add hb,hf.add hg⟩

theorem sub (hf : RealForm f) (hg : RealForm g) : RealForm (fun x => f x - g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨_,ha.sub hb,hf.sub hg⟩

theorem neg (hf : RealForm f) : RealForm (fun x => -f x) := by
  simpa only [zero_sub] using zero.sub hf

theorem mul (hf : RealForm f) (hg : RealForm g) : RealForm (fun x => f x * g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨_,ha.mul hb,hf.mul hg⟩

theorem div (hf : RealForm f) (hg : RealForm g) (hn : ∀ᶠ x in P, g x ≠ 0) :
    RealForm (fun x => f x / g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨_,ha.div hb ((hn.and hg).mono fun _ h => h.2 ▸ h.1),hf.div hg⟩

private theorem bounded {a : Expr} (h : ContinuousAt f 0) (he : f =ᶠ[P] a.eval) :
    a.BoundedGerm := by
  have hv := h.abs.eventually (gt_mem_nhds (show |f 0| < |f 0| + 1 by linarith))
  refine ⟨|f 0| + 1,?_⟩
  filter_upwards [he,hv.filter_mono nhdsWithin_le_nhds] with x hx h
  exact hx ▸ h.le

theorem exp (hf : RealForm f) (h : ContinuousAt f 0) :
    RealForm (fun x => Real.exp (f x)) := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨_,ha.exp (bounded h he),he.mono fun _ hx => congrArg Real.exp hx⟩

theorem sin (hf : RealForm f) (h : ContinuousAt f 0) :
    RealForm (fun x => Real.sin (f x)) := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨_,ha.sin (bounded h he),he.mono fun _ hx => congrArg Real.sin hx⟩

theorem cos (hf : RealForm f) (h : ContinuousAt f 0) :
    RealForm (fun x => Real.cos (f x)) := by
  obtain ⟨a,ha,he⟩ := hf
  let b := Expr.div a (.nat 2)
  have hb : b.Admissible := ha.div (.nat _) (Eventually.of_forall (by simp [Expr.eval]))
  have ht : ContinuousAt (fun x => f x / 2) 0 := h.div_const _
  have hb' : (fun x => f x / 2) =ᶠ[P] b.eval := by
    filter_upwards [he] with x hx
    simp [b,Expr.eval,hx]
  have hs := hb.sin (bounded ht hb')
  refine ⟨a.cosTerm,.sub (.nat _) (.mul (.nat _) (.mul hs hs)),?_⟩
  filter_upwards [he] with x hx
  rw [Expr.cosTerm_eval,hx]

end RealForm

def Form (f : ℝ → ℂ) :=
  RealForm (fun x => (f x).re) ∧ RealForm (fun x => (f x).im)

namespace Form

variable {f g : ℝ → ℂ}

theorem congr (h : Form f) (he : f =ᶠ[P] g) : Form g :=
  ⟨h.1.congr (he.mono fun _ hx => congrArg Complex.re hx),
    h.2.congr (he.mono fun _ hx => congrArg Complex.im hx)⟩

theorem zero : Form (fun _ => 0) := ⟨.zero,.zero⟩
theorem one : Form (fun _ => 1) := ⟨.one,.zero⟩
theorem I : Form (fun _ => Complex.I) := ⟨.zero,.one⟩
theorem var : Form Complex.ofReal := ⟨.var,.zero⟩

theorem neg (h : Form f) : Form (-f) := ⟨h.1.neg,h.2.neg⟩
theorem add (h : Form f) (k : Form g) : Form (f+g) := ⟨h.1.add k.1,h.2.add k.2⟩
theorem mul (h : Form f) (k : Form g) : Form (f*g) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

theorem div (h : Form f) (k : Form g) (hn : ∀ᶠ x in P, g x ≠ 0) : Form (f/g) := by
  have hh : RealForm (fun x => Complex.normSq (g x)) := by
    simp only [Complex.normSq_apply]
    exact (k.1.mul k.1).add (k.2.mul k.2)
  have ht : ∀ᶠ x in P, Complex.normSq (g x) ≠ 0 :=
    hn.mono fun _ hx => by simpa using hx
  simp only [Form, Pi.div_apply,Complex.div_re,Complex.div_im]
  exact ⟨((h.1.mul k.1).div hh ht).add ((h.2.mul k.2).div hh ht),
    ((h.2.mul k.1).div hh ht).sub ((h.1.mul k.2).div hh ht)⟩

theorem exp (h : Form f) (hc : ContinuousAt f 0) :
    Form (fun x => Complex.exp (f x)) := by
  simp only [Form,Complex.exp_re,Complex.exp_im]
  have hr := h.1.exp (Complex.continuous_re.continuousAt.comp hc)
  have hi := Complex.continuous_im.continuousAt.comp hc
  exact ⟨hr.mul (h.2.cos hi),hr.mul (h.2.sin hi)⟩

end Form
end Scalar.Right
