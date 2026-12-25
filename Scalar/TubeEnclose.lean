import Scalar.RecurrenceFold
import Scalar.RecurrenceCover
import Scalar.ChartCoefficient
import Scalar.AnalyticEval

/-! # Multivariate interval tests on rational boxes -/

namespace Scalar.Tail.Tubes
open Numeric Filter Asymptotic
open scoped Topology

def lookup (q : List Box) (i : ℕ) := q[i]?.getD (Box.pt (natQ 0))

theorem lookup_pr : Primrec₂ lookup :=
  Primrec.option_getD.comp₂ Primrec.list_getElem? (.const _)

def ops (p : List Box × ℕ) : MExpr.Ops Box :=
  ⟨fun k ↦ Box.pt (natQ k), lookup p.1, Box.add, fun x y ↦ Box.add x (Box.neg y), Box.mul,
    fun x y ↦ Box.mul x (Box.inv y), fun x ↦ Box.sin x p.2, fun x ↦ Box.exp x p.2⟩

def enclose (a : ℕ) (x : List Box) (n : ℕ) : Box :=
  (ops (x,n)).run a

theorem ops_pr : MExpr.Ops.Uniform ops := by
  open Box in
    exact ⟨pt_pr.comp₂ (natQ_pr.comp₂ .right), lookup_pr.comp₂ (Primrec.fst.comp₂ .left) .right,
      add_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd),
      add_pr.comp (Primrec.fst.comp .snd) (neg_pr.comp (Primrec.snd.comp .snd)),
      mul_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd),
      mul_pr.comp (Primrec.fst.comp .snd) (inv_pr.comp (Primrec.snd.comp .snd)),
      sin_pr.comp₂ .right (Primrec.snd.comp₂ .left),
      exp_pr.comp₂ .right (Primrec.snd.comp₂ .left)⟩

theorem enclose_pr : Primrec fun p : ℕ × List Box × ℕ ↦ enclose p.1 p.2.1 p.2.2 :=
  (MExpr.Ops.uniform_run ops_pr).comp .snd .fst

theorem enclosure_sound (a : MExpr) {x : MExpr.Point} {q : List Box} {n : ℕ}
    (hx : ∀ i, (lookup q i).Contains (x i)) (hv : (enclose a.code q n).Valid) :
    a.Defined x ∧ (enclose a.code q n).Contains (a.eval x) := by
  simp only [enclose, MExpr.Ops.run_code] at hv ⊢
  induction a with
  | nat k =>
    exact ⟨trivial, by simpa [MExpr.fold,MExpr.eval,ops] using Box.pt_contains (natQ k)⟩
  | var i => exact ⟨trivial,hx i⟩
  | add a b ia ib =>
    simp only [MExpr.fold,ops,Box.Valid,Box.add,Bool.and_eq_true] at hv
    exact ⟨⟨(ia hv.1).1,(ib hv.2).1⟩,(ia hv.1).2.add (ib hv.2).2⟩
  | sub a b ia ib =>
    simp only [MExpr.fold,ops,Box.Valid,Box.add,Box.neg,Bool.and_eq_true] at hv
    rw [MExpr.eval,sub_eq_add_neg]
    exact ⟨⟨(ia hv.1).1,(ib hv.2).1⟩,(ia hv.1).2.add (ib hv.2).2.neg⟩
  | mul a b ia ib =>
    simp only [MExpr.fold,ops,Box.Valid,Box.mul,Bool.and_eq_true] at hv
    exact ⟨⟨(ia hv.1).1,(ib hv.2).1⟩,(ia hv.1).2.mul (ib hv.2).2⟩
  | div a b ia ib =>
    simp only [MExpr.fold,ops,Box.Valid,Box.mul,Bool.and_eq_true] at hv
    have hbi : (Box.inv (b.fold (ops (q,n)))).Valid := hv.2
    have hb : (b.fold (ops (q,n))).Valid := (Bool.and_eq_true _ _).mp hbi |>.1
    obtain ⟨hne,hin⟩ := (ib hb).2.inv hbi
    rw [MExpr.eval,div_eq_mul_inv]
    exact ⟨⟨(ia hv.1).1,(ib hb).1,hne⟩,(ia hv.1).2.mul hin⟩
  | sin a ia =>
    have h : (a.fold (ops (q,n))).Valid := (Bool.and_eq_true _ _).mp hv |>.1
    exact ⟨(ia h).1,(ia h).2.sin (n := n) hv⟩
  | exp a ia =>
    have h : (a.fold (ops (q,n))).Valid := (Bool.and_eq_true _ _).mp hv |>.1
    exact ⟨(ia h).1,(ia h).2.exp (n := n) hv⟩

theorem enclosure_converges {α : Type} {l : Filter α} {a : MExpr} {x : MExpr.Point}
    {q : α → List Box} {N : α → ℕ} (hx : ∀ i, Box.Converges (fun j => lookup (q j) i) l (x i))
    (hn : Tendsto N l atTop) (ha : a.Defined x) :
    Box.Converges (fun i ↦ enclose a.code (q i) (N i)) l (a.eval x) := by
  simp only [enclose, MExpr.Ops.run_code]
  induction a with
  | nat k =>
    simpa [MExpr.fold,MExpr.eval,ops] using (Box.const_converges (l := l) (natQ k))
  | var i => exact hx i
  | add a b ia ib => exact (ia ha.1).add (ib ha.2)
  | sub a b ia ib =>
    rw [MExpr.eval,sub_eq_add_neg]
    exact (ia ha.1).add (ib ha.2).neg
  | mul a b ia ib => exact (ia ha.1).mul (ib ha.2)
  | div a b ia ib =>
    rw [MExpr.eval,div_eq_mul_inv]
    exact (ia ha.1).mul ((ib ha.2.1).inv ha.2.2)
  | sin a ia => exact (ia ha).sin hn
  | exp a ia => exact (ia ha).exp hn

def axial (W : RBox) : List Box :=
  Box.pt (natQ 0) :: W.map fun x => (x.1,subQ x.2 x.1,true)

theorem axial_pr : Primrec axial :=
  open Primrec in
  list_cons.comp (const _) (list_map .id
    ((fst.comp snd).pair ((subQ_pr.comp (snd.comp snd) (fst.comp snd)).pair (const true))))

variable {d : ℕ} {W U : RBox} {c : Ang d}

/-- Closure of the angular box, in the finite product topology. -/
def closedBox (d : ℕ) (W : RBox) : Set (Ang d) :=
  Set.Icc (fun i => lower W i.val) (fun i => upper W i.val)

theorem axial_contains (hw : W.length = d) (hc : c ∈ closedBox d W) (i : ℕ) :
    (lookup (axial W) i).Contains (aenv c i) := by
  cases i with
  | zero => simpa [lookup,axial,aenv,env] using Box.pt_contains (natQ 0)
  | succ i =>
    by_cases h : i < d
    · have l := hc.1 ⟨i,h⟩
      have r := hc.2 ⟨i,h⟩
      have hj : i < W.length := hw.symm ▸ h
      simp only [lower,upper,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
        Option.getD_some] at l r
      simp [Box.Contains,lookup,axial,aenv,env,h,hj,abs_of_nonneg (sub_nonneg.mpr l),r]
    · have hj : W.length ≤ i := by omega
      simpa [lookup,axial,List.getElem?_eq_none hj,aenv,env,h] using Box.pt_contains (natQ 0)

structure Shrinks (c : Ang d) (W : ℕ → RBox) : Prop where
  len : ∀ k, (W k).length = d
  inside : ∀ k, inBox (List.ofFn c) (W k)
  low : ∀ i : Fin d, Tendsto (fun k => lower (W k) i.val) atTop (𝓝 (c i))
  high : ∀ i : Fin d, Tendsto (fun k => upper (W k) i.val) atTop (𝓝 (c i))

theorem shrink (c : Ang d) : ∃ W, Shrinks c W := by
  let e (k : ℕ) := 1 / ((k:ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (k) : 0 < e k := by unfold e; positivity
  choose l hl hl' using fun k (i : Fin d) => between (sub_lt_self (c i) (hp k))
  choose r hr hr' using fun k (i : Fin d) => between (lt_add_of_pos_right (c i) (hp k))
  let W (k) := List.ofFn fun i => (l k i,r k i)
  have h₁ (k) (i : Fin d) : lower (W k) i = val (l k i) := by
    simp [lower,W,List.getD_eq_getElem?_getD]
  have h₂ (k) (i : Fin d) : upper (W k) i = val (r k i) := by
    simp [upper,W,List.getD_eq_getElem?_getD]
  refine ⟨W,fun k => List.length_ofFn,fun k => box_iff.mpr ⟨List.length_ofFn,?_⟩,?_,?_⟩
  · intro i
    rw [h₁,h₂]
    exact ⟨hl' k i,hr k i⟩
  · intro i
    simp only [h₁]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds (x := c i) |>.sub he)
      tendsto_const_nhds (fun k => (hl k i).le) (fun k => (hl' k i).le)
  · intro i
    simp only [h₂]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds (x := c i) |>.add he)
      (fun k => (hr k i).le) (fun k => (hr' k i).le)

theorem Shrinks.converges {W : ℕ → RBox} (hw : Shrinks c W) (i : ℕ) :
    Box.Converges (fun k => lookup (axial (W k)) i) atTop (aenv c i) := by
  cases i with
  | zero => simpa [lookup,axial,aenv,env] using Box.const_converges (l := atTop (α := ℕ)) (natQ 0)
  | succ i =>
    by_cases h : i < d
    · have hj (k) : i < (W k).length := by rw [hw.len]; exact h
      have hl := hw.low ⟨i,h⟩
      have hr := hw.high ⟨i,h⟩
      simp only [lower,upper,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hj _),
        Option.getD_some] at hl hr
      simp [lookup,axial,aenv,env,h,hj]
      exact ⟨hl,by simpa using hr.sub hl,.of_forall fun _ => rfl⟩
    · have hj (k) : (W k).length ≤ i := by rw [hw.len]; omega
      simpa [lookup,axial,List.getElem?_eq_none (hj _),aenv,env,h] using
        Box.const_converges (l := atTop (α := ℕ)) (natQ 0)

end Scalar.Tail.Tubes
