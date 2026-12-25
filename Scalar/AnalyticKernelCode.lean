import Scalar.AnalyticFraction
import Scalar.CompactNormalize

/-!
# Coding and enclosing a normalized Taylor remainder

The constant coefficient is evaluated at zero. The error includes
both its numerical error and twice the size of the input interval.
-/

namespace Scalar.Series
open Numeric Expr.Compiler Nat Filter
open scoped Topology

theorem digit_pr (p q : ℕ) : Primrec fun n ↦ (digit p q n).code := by
  have h := Primrec.nat_mod.comp Primrec.id (.const 4)
  apply (Primrec.ite (Primrec.eq.comp h (.const p)) (.const (Expr.nat 1).code)
    (Primrec.ite (Primrec.eq.comp h (.const q))
      (.const (Expr.sub (.nat 0) (.nat 1)).code) (.const (Expr.nat 0).code))).of_eq
  intro n
  unfold digit
  simp only [id_eq]
  split_ifs <;> rfl

theorem coeff_pr : Primrec₂ fun j n ↦ (coeff j n).code := by
  have h : Primrec fun p : ℕ × ℕ ↦
      (if p.1 = 0 then Expr.nat 1 else if p.1 = 1 then digit 1 3 p.2 else digit 0 2 p.2).code := by
    apply (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const (Expr.nat 1).code)
      (Primrec.ite (Primrec.eq.comp .fst (.const 1)) ((digit_pr 1 3).comp .snd)
        ((digit_pr 0 2).comp .snd))).of_eq
    intro p
    split_ifs <;> rfl
  exact ((bin_pr 5).comp h ((tag_pr 0).comp (factorial_pr.comp .snd))).to₂

def baseCode (j x : ℕ) : ℕ :=
  if j = 0 then pair 7 x else if j = 1 then pair 6 x else cosCode x

theorem baseCode_pr : Primrec₂ baseCode :=
  (Primrec.ite (Primrec.eq.comp .fst (.const 0)) ((tag_pr 7).comp .snd)
    (Primrec.ite (Primrec.eq.comp .fst (.const 1)) ((tag_pr 6).comp .snd)
      (cos_pr.comp .snd))).to₂

def kernelCode (p : ℕ × ℕ) (n : ℕ) : ℕ :=
  Nat.rec (baseCode p.1 p.2) (fun i z ↦ bin 5 (bin 3 z (coeff p.1 i).code) p.2) n

theorem kernelCode_pr : Primrec₂ kernelCode := by
  have h : Primrec₂ (fun p q : ℕ × ℕ ↦ bin 5 (bin 3 q.2 (coeff p.1 q.1).code) p.2) := by
    have hc : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ ↦ (coeff p.1.1 p.2.1).code) :=
      coeff_pr.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)
    exact ((bin_pr 5).comp ((bin_pr 3).comp (Primrec.snd.comp .snd) hc)
      (Primrec.snd.comp .fst)).to₂
  exact Primrec.nat_rec (baseCode_pr.comp .fst .snd) h

theorem kernelCode_spec (j n : ℕ) (a : Expr) :
    kernelCode (j,a.code) n = (kernel j a n).code := by
  induction n with
  | zero =>
    change baseCode j a.code = (base j a).code
    unfold baseCode base
    split_ifs <;> rfl
  | succ n ih =>
    change bin 5 (bin 3 (kernelCode (j,a.code) n) (coeff j n).code) a.code = _
    rw [ih]
    rfl

def atZero (x t : ℕ) := sample x (natQ 0) t

theorem atZero_pr : Primrec₂ atZero :=
  ((sample_pr.comp (Primrec.fst.pair ((Primrec.const (natQ 0)).pair .snd))).of_eq
    (fun _ ↦ rfl)).to₂

theorem atZero_converges {a : Expr} (ha : a.Defined 0) :
    Box.Converges (atZero a.code) atTop (a.eval 0) := by
  have hd : a.Defined (val (natQ 0)) := by simpa using ha
  have hh := sample_converges hd
  rw [nat_val,Nat.cast_zero] at hh
  exact hh

theorem atZero_sound {a : Expr} {t : ℕ} (h : (atZero a.code t).Valid) :
    a.Defined 0 ∧ (atZero a.code t).Contains (a.eval 0) := by
  simpa only [atZero,sample,nat_val,Nat.cast_zero] using
    enclosure_sound a (n := t) (Box.pt_contains (natQ 0)) h

def mag (b : Box) := addQ (absQ b.1) b.2.1
def widen (a b : Box) : Box :=
  (a.1,addQ a.2.1 (mulQ (natQ 2) (mag b)),a.2.2 && b.2.2 && decide (ltQ (mag b) (natQ 1)))

theorem mag_pr : Primrec mag :=
  addQ_pr.comp (absQ_pr.comp .fst) (Primrec.fst.comp .snd)

theorem widen_pr : Primrec₂ widen := by
  open Primrec in
    exact ((fst.comp .fst).pair
      ((addQ_pr.comp (fst.comp (snd.comp .fst)) (mulQ_pr.comp (.const _) (mag_pr.comp .snd))).pair
      (Primrec.and.comp (Primrec.and.comp (snd.comp (snd.comp .fst)) (snd.comp (snd.comp .snd)))
        (ltQ_pr.comp (mag_pr.comp .snd) (.const _)).decide))).to₂

theorem mag_limit {b : ℕ → Box} {x : ℝ} (hb : Box.Converges b atTop x) :
    Tendsto (fun t ↦ val (mag (b t))) atTop (𝓝 |x|) := by
  simpa only [mag,add_val,abs_val,add_zero] using hb.center.abs.add hb.radius

theorem widen_converges {a b : ℕ → Box} {x : ℝ} (ha : Box.Converges a atTop x)
    (hb : Box.Converges b atTop 0) :
    Box.Converges (fun t ↦ widen (a t) (b t)) atTop x := by
  have hm := mag_limit hb
  rw [abs_zero] at hm
  refine ⟨ha.center,?_,?_⟩
  · simpa only [widen,add_val,mul_val,nat_val,Nat.cast_ofNat,mul_zero,add_zero] using
      ha.radius.add (hm.const_mul 2)
  · filter_upwards [ha.good,hb.good,hm.eventually_lt_const zero_lt_one] with t h k ht
    simpa [widen,Box.Valid,ltQ_iff] using And.intro (And.intro h k) ht

theorem widen_sound (j n : ℕ) {a : Expr} {b : Box} {x : ℝ} {t : ℕ}
    (ha : (kernel j a n).Defined x)
    (hv : (widen (atZero (coeff j n).code t) b).Valid)
    (hb : b.Valid → b.Contains (a.eval x)) :
    (widen (atZero (coeff j n).code t) b).Contains ((kernel j a n).eval x) := by
  simp only [widen,Box.Valid,Bool.and_eq_true,decide_eq_true_eq,ltQ_iff,nat_val,Nat.cast_one] at hv
  have hm : |a.eval x| ≤ val (mag b) := by simpa [mag] using (hb hv.1.2).bound
  have he := kernel_estimate j n (hm.trans hv.2.le) ha
  have hc := (atZero_sound (a := coeff j n) (t := t) hv.1.1).2
  simp only [Box.Contains,widen,add_val,mul_val,nat_val,Nat.cast_ofNat] at hc ⊢
  linarith [abs_sub_le ((kernel j a n).eval x) ((coeff j n).eval 0)
    (val (atZero (coeff j n).code t).1)]

end Scalar.Series
