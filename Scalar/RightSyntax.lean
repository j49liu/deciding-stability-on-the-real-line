import Scalar.RightElimination
import Scalar.AnalyticBasic

/-! Applying the tower argument to every gate in a regular scalar expression. -/
noncomputable section
namespace Scalar.Right
open Filter Set
open scoped Topology

theorem smooth_eval {a : Expr} (ha : a.Regular) : Smooth (fun x => (a.eval x : ℂ)) := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (Complex.ofRealCLM.analyticAt _).comp
    (Expr.analyticAt_eval (ha x (show 0 < x from hx).ne'))

def elt {a : Expr} (ha : a.Regular) := germ _ (smooth_eval ha)

theorem analytic_elt {a : Expr} (ha : a.AnalyticInput) : Reg (j (elt ha.1)) := by
  have h : AnalyticAt ℝ (fun t => (a.field t : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp ha.2
  refine ⟨_,_,h,rfl,congrArg j (germ_eq.mpr ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [Expr.field,(show 0 < t from ht).ne']

variable {a b : Expr}

theorem elt_add (ha : a.Regular) (hb : b.Regular) (hc : (a.add b).Regular) :
    j (elt hc) = j (elt ha) + j (elt hb) := by
  rw [← map_add]
  apply congrArg j
  apply (germ_eq (hg := (smooth_eval ha).add (smooth_eval hb))).mpr
  filter_upwards with t; simp [Expr.eval]

theorem elt_sub (ha : a.Regular) (hb : b.Regular) (hc : (a.sub b).Regular) :
    j (elt hc) = j (elt ha) - j (elt hb) := by
  rw [← map_sub,sub_eq_add_neg]
  apply congrArg j
  apply (germ_eq (hg := (smooth_eval ha).add (smooth_eval hb).neg)).mpr
  filter_upwards with t; simp [Expr.eval,sub_eq_add_neg]

theorem elt_mul (ha : a.Regular) (hb : b.Regular) (hc : (a.mul b).Regular) :
    j (elt hc) = j (elt ha) * j (elt hb) := by
  rw [← map_mul]
  apply congrArg j
  apply (germ_eq (hg := (smooth_eval ha).mul (smooth_eval hb))).mpr
  filter_upwards with t; simp [Expr.eval]

theorem elt_div (ha : a.Regular) (hb : b.Regular) (hc : (a.div b).Regular) :
    j (elt hc) = j (elt ha) / j (elt hb) := by
  have hn : j (elt hb) ≠ 0 := by
    apply j_ne
    intro h
    obtain ⟨t,ht,he⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      (germ_zero.mp h)).exists
    exact (hc t (show 0 < t from ht).ne').2.2 (Complex.ofReal_eq_zero.mp he)
  rw [eq_div_iff hn,← map_mul]
  apply congrArg j
  apply (germ_eq (hf := (smooth_eval hc).mul (smooth_eval hb))).mpr
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [Expr.eval, (hc t (show 0 < t from ht).ne').2.2]

theorem elt_exp (ha : a.Regular) (hc : a.exp.Regular) : elt hc = Exp (elt ha) := by
  unfold elt
  rw [exp_germ,germ_eq]
  filter_upwards with t; simp [Expr.eval]

def I := cst Complex.I

theorem elt_sin (ha : a.Regular) (hc : a.sin.Regular) :
    j (elt hc) = (j (Exp (-elt ha * I)) - j (Exp (elt ha * I))) * j I / 2 := by
  rw [eq_div_iff (by norm_num : (2:K) ≠ 0)]
  have htwo : (2:K) = j (cst 2) := by
    have h : (j.comp coeff) 2 = 2 := map_ofNat _ _
    exact h.symm
  rw [htwo,← map_mul,← map_sub,← map_mul]
  apply congrArg j
  let hi := Smooth.const Complex.I
  let h := smooth_eval ha
  have e : Exp (-elt ha * I) = germ _ (h.neg.mul hi).exp := exp_germ (h.neg.mul hi)
  have e' : Exp (elt ha * I) = germ _ (h.mul hi).exp := exp_germ (h.mul hi)
  rw [e,e',sub_eq_add_neg]
  apply (germ_eq (hf := (smooth_eval hc).mul (Smooth.const 2))
    (hg := ((h.neg.mul hi).exp.add (h.mul hi).exp.neg).mul hi)).mpr
  filter_upwards with t
  simp [Expr.eval,Complex.sin,sub_eq_add_neg]


variable {B : Fld} {P : Fld → Prop}

theorem Built.expr (hex : ExpClosed B) (hi : j I ∈ B) (hx : X ∈ B)
    (ha : a.Regular) (hp : Persistent P) (h : Built B P) :
    Built B (fun S => P S ∧ j (elt ha) ∈ S) := by
  induction a generalizing P with
  | var => exact h.imp fun S hS hk => ⟨hk,hS hx⟩
  | nat n =>
    have he : j (elt ha) = n := by
      have h1 : elt ha = coeff n := by
        apply (germ_eq (hg := Smooth.const (n:ℂ))).mpr
        filter_upwards with t; simp [Expr.eval]
      rw [h1,map_natCast,map_natCast]
    exact h.imp fun S _ hk => ⟨hk,he ▸ S.natCast_mem n⟩
  | add a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_add fa fb ha) ▸ S.add_mem h1 h2⟩
  | sub a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_sub fa fb ha) ▸ S.sub_mem h1 h2⟩
  | mul a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_mul fa fb ha) ▸ S.mul_mem h1 h2⟩
  | div a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2.1
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_div fa fb ha) ▸ S.div_mem h1 h2⟩
  | exp a ih =>
    have fa : a.Regular := ha
    have h1 := (ih fa hp h).exp (a := elt fa) hex (hp.and_mem _) (fun _ _ k => k.2)
    exact h1.imp fun S _ hk => ⟨hk.1.1,by rw [elt_exp fa ha]; exact hk.2⟩
  | sin a ih =>
    have fa : a.Regular := ha
    have h1 := (ih fa hp h).exp (a := elt fa * I) hex (hp.and_mem _) (fun S hS k => by
      rw [map_mul]; exact S.mul_mem k.2 (hS hi))
    have h2 := h1.exp (a := -elt fa * I) hex ((hp.and_mem _).and_mem _) (fun S hS k => by
      rw [map_mul,map_neg]; exact S.mul_mem (S.neg_mem k.1.2) (hS hi))
    apply h2.imp
    rintro S hS ⟨⟨⟨hk,_⟩,h1⟩,h2⟩
    refine ⟨hk,?_⟩
    rw [elt_sin fa ha]
    exact S.div_mem (S.mul_mem (S.sub_mem h2 h1) (hS hi)) (by simp)

theorem eliminate (hm : B ≤ M) (hex : ExpClosed B) (hi : j I ∈ B) (hx : X ∈ B)
    (ha : a.Regular) (hr : j (elt ha) ∈ M) : j (elt ha) ∈ B := by
  obtain ⟨S,E,t,_,he⟩ := (Built.init hm).expr hex hi hx ha (fun _ _ _ h => h)
  exact t.inter _ he hr

end Scalar.Right
