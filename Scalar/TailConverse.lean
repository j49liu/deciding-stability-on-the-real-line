import Scalar.Local
import Scalar.Lower

/-! Closed-term tests reduce to the isolated local problems even on flat, odd fields. -/
noncomputable section
namespace Scalar.Tail
open Filter Topology AnalyticReduction
open scoped ContDiff

def flatCub (a : Expr) : Expr :=
  let y := Expr.mul .var .var
  .mul (cub a) (.exp (.div (.sub (.nat 0) (.nat 1)) (.mul y y)))

theorem flatCub_code : CanBuild flatCub :=
  CanBuild.cub_code.mul (CanBuild.const _)

theorem flatCub_eval (a : Expr) : (flatCub a).field = damp (cub a).field := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  rw [damp_eq _ hx]
  simp [flatCub,Expr.field,Expr.eval,hx,div_eq_mul_inv,show x^4=x*x*(x*x) by ring]

theorem flatCub_input {a : Expr} (ha : a.Defined 0) :
    FlatOdd (flatCub a) ∧ Isolated (flatCub a).field := by
  have ham : Amplitude (cub a).field := by
    simp only [show (cub a).field = fun x => x * (a.eval 0 ^ 2 - x ^ 2) from funext (cub_eval a)]
    exact .mul .id ((Amplitude.const _).sub (Amplitude.id.pow 2))
  refine ⟨⟨⟨?_,by rw [flatCub_eval]; exact ham.smooth_damp⟩,?_,?_⟩,?_⟩
  · intro x hx; simp [flatCub,cub,Expr.Defined,Expr.eval,hx,freeze_defined ha]
  · intro x; simp [flatCub_eval,damp,cub_eval,show (-x)^4=x^4 by ring]
  · rw [flatCub_eval]; exact ham.flat_damp
  · obtain ⟨r,hr,hh⟩ := cub_isolated (a := a)
    refine ⟨r,hr,fun x hx hl => ?_⟩
    rw [flatCub_eval,damp_eq _ hx]
    exact mul_ne_zero (hh x hx hl) (Real.exp_ne_zero _)

theorem flatCub_las {a : Expr} (ha : a.Defined 0) :
    LAS (flatCub a).field ↔ a.eval 0 = 0 := by
  have hf := ((flatCub_input ha).1.1.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  rw [← cub_las ha,las_iff hf (Expr.field_zero _),las_iff (cub_input ha).lipschitz (Expr.field_zero _)]
  have he (x : ℝ) (hx : x ≠ 0) : x * (flatCub a).field x < 0 ↔ x * (cub a).field x < 0 := by
    rw [flatCub_eval,damp_eq _ hx,← mul_assoc]
    exact ⟨fun h => neg_of_mul_neg_left h (Real.exp_pos _).le,fun h => mul_neg_of_neg_of_pos h (Real.exp_pos _)⟩
  simp_rw [show ∀ r : ℝ, (∀ x : ℝ, x ≠ 0 → |x| < r → x * (flatCub a).field x < 0) ↔
    (∀ x : ℝ, x ≠ 0 → |x| < r → x * (cub a).field x < 0) from
      fun r => forall_congr' fun x => forall_congr' fun hx => forall_congr' fun _ => he x hx]

def flatInput (a : Expr) := FlatOdd a ∧ Isolated a.field

theorem flat_ls_implies_zero (h : Solves flatInput (fun a => LS a.field)) : ZeroTest := by
  obtain ⟨g,hg,hc⟩ := flatCub_code
  apply h.precompose flatCub g hg hc (fun _ ha => flatCub_input ha)
  intro a ha
  have hp := flatCub_input ha
  exact (ls_iff_las_of_isolated (hp.1.1.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
    (Expr.field_zero _) hp.2).trans (flatCub_las ha)

theorem flat_las_implies_zero (h : Solves flatInput (fun a => LAS a.field)) : ZeroTest := by
  obtain ⟨g,hg,hc⟩ := flatCub_code
  exact h.precompose flatCub g hg hc (fun _ ha => flatCub_input ha) (fun _ ha => flatCub_las ha)

theorem sign_implies_zero (h : Solves Promise Positive) : ZeroTest := by
  let F := fun a : Expr => (flatCub a).substitute right
  obtain ⟨g,hg,hc⟩ := flatCub_code
  have H {a : Expr} (ha : a.Defined 0) : LocalInput (flatCub a) := by
    obtain ⟨⟨⟨hr,hd⟩,_,_⟩,hi⟩ := flatCub_input ha
    refine ⟨?_,(hd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz,hi⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hr _ hx
  apply h.negate.precompose F _ ((Expr.substituteCode_primrec right).comp hg)
    (fun a => by simp [hc,F,Expr.substituteCode_spec]) (fun _ ha => (sides (H ha)).1)
  intro a ha
  rw [← negative_iff (sides (H ha)).1,← flatCub_las ha,las_signs (H ha)]
  refine ⟨fun hn => ⟨hn,?_⟩,And.left⟩
  filter_upwards [hn,eventually_gt_atTop (0:ℝ)] with t ht hp
  have hodd := (flatCub_input ha).1.2.1 t⁻¹
  simp [Expr.field,hp.ne'] at hodd
  simp only [Expr.eval_substitute,eval_right,eval_left] at ht ⊢
  rw [hodd]; exact neg_pos.mpr ht

end Scalar.Tail
