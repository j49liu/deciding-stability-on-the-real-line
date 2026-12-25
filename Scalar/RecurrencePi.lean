import Scalar.RecurrenceSearch
import Scalar.RecurrenceCover
import Scalar.AnalyticEval

/-!
# Testing strict inequalities with one copy of π

A pair of rationals on opposite sides of π is certified by the sign of
sine on (3,4). Strict linear inequalities can then be tested at both ends.
-/

namespace Scalar.Tail.Search
open Numeric Primrec Real

private theorem sign_left {x : ℝ} (hl : 3 < x) (hu : x < 4) : 0 < sin x ↔ x < π := by
  refine ⟨fun h => ?_,sin_pos_of_pos_of_lt_pi (by linarith)⟩
  by_contra! he
  have hn := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr he) (by linarith [pi_gt_three])
  rw [sin_sub_pi] at hn
  linarith

private theorem sign_right {x : ℝ} (hl : 3 < x) (hu : x < 4) : sin x < 0 ↔ π < x := by
  constructor
  · exact fun h => lt_of_not_ge fun he => h.not_ge
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) he)
  · intro hx
    have hn := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx) (by linarith [pi_gt_three])
    rw [sin_sub_pi] at hn
    linarith

variable {α : Type} [Primcodable α] {a b : α → QCode}

theorem smaller (ha : Primrec a) (hb : Primrec b) :
    REPred (fun x => val (a x) < val (b x)) :=
  (ltQ_pr.comp ha hb).computablePred.to_re.of_eq fun _ => ltQ_iff ..

theorem pos (ha : Primrec a) : REPred (fun x => 0 < val (a x)) :=
  (smaller (const (natQ 0)) ha).of_eq fun _ => by simp

private theorem left_re (T : SignTests) : REPred (fun q : QCode => 3 < val q ∧ val q < π) := by
  let P (q : QCode) (n : ℕ) := T.pos (Expr.sin .var).code q n
  have hP : PrimrecRel P := T.primPos.comp ((const _).pair Primrec.id)
  have hs := exists_re (P := P) hP.computablePred
  have hl := smaller (const (natQ 3)) (Primrec.id (α := QCode))
  have hr := smaller (Primrec.id (α := QCode)) (const (natQ 4))
  apply (both hl (both hr hs)).of_eq
  intro q
  simp [P,T.pos_iff,Expr.Defined,Expr.eval]
  exact fun h => ⟨fun hv => (sign_left h hv.1).mp hv.2,fun hv =>
    ⟨hv.trans pi_lt_four,(sign_left h (hv.trans pi_lt_four)).mpr hv⟩⟩

private theorem right_re (T : SignTests) : REPred (fun q : QCode => π < val q ∧ val q < 4) := by
  let P (q : QCode) (n : ℕ) := T.neg (Expr.sin .var).code q n
  have hP : PrimrecRel P := T.primNeg.comp ((const _).pair Primrec.id)
  have hs := exists_re (P := P) hP.computablePred
  have hl := smaller (const (natQ 3)) (Primrec.id (α := QCode))
  have hr := smaller (Primrec.id (α := QCode)) (const (natQ 4))
  apply (both hl (both hr hs)).of_eq
  intro q
  simp [P,T.neg_iff,Expr.Defined,Expr.eval]
  exact ⟨fun h => ⟨(sign_right h.1 h.2.1).mp h.2.2,h.2.1⟩,fun h =>
    ⟨pi_gt_three.trans h.1,h.2,(sign_right (pi_gt_three.trans h.1) h.2).mpr h.1⟩⟩

private theorem linear_iff (a b : ℝ) :
    (∃ q : QCode × QCode, (3 < val q.1 ∧ val q.1 < π) ∧ (π < val q.2 ∧ val q.2 < 4) ∧
      a * val q.1 < b ∧ a * val q.2 < b) ↔ a * π < b := by
  constructor
  · rintro ⟨⟨l,r⟩,⟨_,hl⟩,⟨hr,_⟩,h₁,h₂⟩
    rcases le_total 0 a with ha|ha
    · exact (mul_le_mul_of_nonneg_left hr.le ha).trans_lt h₂
    · exact (mul_le_mul_of_nonpos_left hl.le ha).trans_lt h₁
  · intro h
    have ho : IsOpen {x : ℝ | 3 < x ∧ x < 4 ∧ a*x < b} :=
      (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt continuous_id continuous_const).inter
        (isOpen_lt (continuous_const.mul continuous_id) continuous_const))
    obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp ho π ⟨pi_gt_three,pi_lt_four,h⟩
    obtain ⟨l,hl,hl'⟩ := between (show π-d < π by linarith)
    obtain ⟨r,hr,hr'⟩ := between (show π < π+d by linarith)
    have h₁ := hs (show val l ∈ Metric.ball π d by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    have h₂ := hs (show val r ∈ Metric.ball π d by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    exact ⟨(l,r),⟨h₁.1,hl'⟩,⟨hr,h₂.2.1⟩,h₁.2.2,h₂.2.2⟩

theorem linear (ha : Primrec a) (hb : Primrec b) :
    REPred (fun x => val (a x) * π < val (b x)) := by
  let P (x : α) (q : QCode × QCode) := (3 < val q.1 ∧ val q.1 < π) ∧ (π < val q.2 ∧ val q.2 < 4) ∧
    val (a x) * val q.1 < val (b x) ∧ val (a x) * val q.2 < val (b x)
  have hl : Primrec fun p : α × QCode × QCode => p.2.1 := fst.comp snd
  have hr : Primrec fun p : α × QCode × QCode => p.2.2 := snd.comp snd
  have h₁ := smaller (mulQ_pr.comp (ha.comp fst) hl) (hb.comp fst)
  have h₂ := smaller (mulQ_pr.comp (ha.comp fst) hr) (hb.comp fst)
  have hp : REPred fun x : α × QCode × QCode => P x.1 x.2 :=
    both (pre (left_re signTests) hl) (both (pre (right_re signTests) hr) ((both h₁ h₂).of_eq fun _ => by simp))
  exact (someP (P := P) hp).of_eq fun _ => linear_iff ..

end Scalar.Tail.Search
