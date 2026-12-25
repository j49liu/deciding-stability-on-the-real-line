import Scalar.AnalyticKernelCode

/-!
# Finite certificates for a uniform enclosure

We reuse the expression tree as a coding of interval computations.
A literal codes a closed term. A subtraction with a positive literal
on the left encodes a normalized Taylor remainder. The unused unary
nodes allow the left operand of ordinary subtraction to be marked.
-/
namespace Scalar.Series
open Numeric Nat Expr.Compiler AnalyticReduction Filter
open scoped Topology

def tag : Expr → ℕ
  | .nat n => n
  | _ => 0

noncomputable def raw : Expr → Expr
  | .nat n => freeze (Expr.Compiler.decode n)
  | .var => .var
  | .add p q => .add (raw p) (raw q)
  | .sub p q =>
    if tag p = 0 then .sub (raw p) (raw q) else
      kernel (tag p).pred.unpair.1 (raw q) (tag p).pred.unpair.2
  | .mul p q => .mul (raw p) (raw q)
  | .div p q => .div (raw p) (raw q)
  | .sin p | .exp p => raw p

def box (t : ℕ) : Expr → Box
  | .nat n => atZero (Expr.Compiler.normalize n) t
  | .var => window t
  | .add p q => Box.add (box t p) (box t q)
  | .sub p q =>
    if tag p = 0 then Box.add (box t p) (Box.neg (box t q)) else
      widen (atZero (coeff (tag p).pred.unpair.1 (tag p).pred.unpair.2).code t) (box t q)
  | .mul p q => Box.mul (box t p) (box t q)
  | .div p q => Box.mul (box t p) (Box.inv (box t q))
  | .sin p | .exp p => box t p

theorem box_sound (p : Expr) {x : ℝ} {t : ℕ} (hx : |x| ≤ (radius t : ℝ))
    (hd : (raw p).Defined x) (hv : (box t p).Valid) :
    (box t p).Contains ((raw p).eval x) := by
  induction p with
  | nat n =>
    rw [raw,freeze_eval,box,← code_decode]
    rw [box,← code_decode] at hv
    exact (atZero_sound hv).2
  | var => exact window_contains hx
  | add p q hp hq =>
    have hv' : (box t p).Valid ∧ (box t q).Valid := Bool.and_eq_true_iff.mp hv
    exact (hp hd.1 hv'.1).add (hq hd.2 hv'.2)
  | sub p q hp hq =>
    rw [raw] at hd ⊢
    rw [box] at hv ⊢
    split_ifs at hd hv ⊢
    · have hv' : (box t p).Valid ∧ (box t q).Valid := Bool.and_eq_true_iff.mp hv
      rw [Expr.eval,sub_eq_add_neg]
      exact (hp hd.1 hv'.1).add (hq hd.2 hv'.2).neg
    · exact widen_sound _ _ hd hv (hq (kernel_subterm _ _ hd))
  | mul p q hp hq =>
    have hv' : (box t p).Valid ∧ (box t q).Valid := Bool.and_eq_true_iff.mp hv
    exact (hp hd.1 hv'.1).mul (hq hd.2 hv'.2)
  | div p q hp hq =>
    have hv' : (box t p).Valid ∧ (Box.inv (box t q)).Valid := Bool.and_eq_true_iff.mp hv
    have hvq : (box t q).Valid := (Bool.and_eq_true_iff.mp hv'.2).1
    rw [raw,Expr.eval,div_eq_mul_inv]
    exact (hp hd.1 hv'.1).mul ((hq hd.2.1 hvq).inv hv'.2).2
  | sin p hp | exp p hp => exact hp hd hv

theorem Good.recipe {a c : Expr} (h : Good a c) :
    ∃ p : Expr, raw p = a ∧ Box.Converges (fun t ↦ box t p) atTop (c.eval 0) := by
  induction h with
  | @const c hc =>
    refine ⟨.nat c.code,by rw [raw,decode_code],?_⟩
    simp only [box,normalize_code,freeze_eval]
    exact atZero_converges hc
  | var => exact ⟨.var,rfl,by simpa [Expr.eval,box] using window_converges⟩
  | add _ _ ia ib =>
    obtain ⟨p,hp,ht⟩ := ia
    obtain ⟨q,hq,hu⟩ := ib
    exact ⟨.add p q,by rw [raw,hp,hq],ht.add hu⟩
  | sub _ _ ia ib =>
    obtain ⟨p,hp,ht⟩ := ia
    obtain ⟨q,hq,hu⟩ := ib
    refine ⟨.sub (.sin p) q,by simp [raw,tag,hp,hq],?_⟩
    rw [Expr.eval,sub_eq_add_neg]
    exact ht.add hu.neg
  | mul _ _ ia ib =>
    obtain ⟨p,hp,ht⟩ := ia
    obtain ⟨q,hq,hu⟩ := ib
    exact ⟨.mul p q,by rw [raw,hp,hq],ht.mul hu⟩
  | div _ _ hn ia ib =>
    obtain ⟨p,hp,ht⟩ := ia
    obtain ⟨q,hq,hu⟩ := ib
    refine ⟨.div p q,by rw [raw,hp,hq],?_⟩
    rw [Expr.eval,div_eq_mul_inv]
    exact ht.mul (hu.inv hn)
  | ker j n _ hz _ ia =>
    obtain ⟨p,hp,ht⟩ := ia
    rw [hz] at ht
    refine ⟨.sub (.nat (pair j n + 1)) p,by simp [raw,tag,hp],?_⟩
    simp only [box,tag,add_one_ne_zero,ite_false,Nat.pred_succ,unpair_pair]
    exact widen_converges (atZero_converges ((coeff_spec j n).2 0)) ht


abbrev Record := ℕ × ℕ × Box

def branch (t : ℕ) (a b : Record) : Record :=
  if a.1 = 0 then (0,bin 3 a.2.1 b.2.1,Box.add a.2.2 (Box.neg b.2.2)) else
    let p := a.1.pred.unpair
    (0,kernelCode (p.1,b.2.1) p.2,widen (atZero (coeff p.1 p.2).code t) b.2.2)

def recipeOps (t : ℕ) : Expr.Ops Record :=
  ⟨fun i ↦ (i,Expr.substituteCode (.nat 0) (Expr.Compiler.normalize i),
               atZero (Expr.Compiler.normalize i) t),
    (0,Expr.var.code,window t),
    fun a b ↦ (0,bin 2 a.2.1 b.2.1,Box.add a.2.2 b.2.2),branch t,
    fun a b ↦ (0,bin 4 a.2.1 b.2.1,Box.mul a.2.2 b.2.2),
    fun a b ↦ (0,bin 5 a.2.1 b.2.1,Box.mul a.2.2 (Box.inv b.2.2)),
    fun a ↦ (0,a.2),fun a ↦ (0,a.2)⟩

private theorem branch_pr {α : Type} [Primcodable α] {t : α → ℕ} {a b : α → Record}
    (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun z ↦ branch (t z) (a z) (b z) := by
  open Primrec in
    have x := fst.comp (snd.comp ha)
    have y := fst.comp (snd.comp hb)
    have u := snd.comp (snd.comp ha)
    have v := snd.comp (snd.comp hb)
    have p := Primrec.unpair.comp (pred.comp (fst.comp ha))
    have hc := coeff_pr.comp (fst.comp p) (snd.comp p)
    have hk := kernelCode_pr.comp ((fst.comp p).pair y) (snd.comp p)
    exact Primrec.ite (Primrec.eq.comp (fst.comp ha) (.const 0))
      ((Primrec.const 0).pair (((bin_pr 3).comp x y).pair (Box.add_pr.comp u (Box.neg_pr.comp v))))
      ((Primrec.const 0).pair (hk.pair (widen_pr.comp (atZero_pr.comp hc ht) v)))

private theorem recipeOps_pr : Expr.Ops.Uniform recipeOps := by
  open Primrec in
    have a := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := Record × Record))
    have b := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := Record × Record))
    have x := fst.comp (snd.comp a)
    have y := fst.comp (snd.comp b)
    have u := snd.comp (snd.comp a)
    have v := snd.comp (snd.comp b)
    have hf := Expr.substituteCode_primrec (.nat 0)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (snd.pair ((hf.comp (normalize_pr.comp .snd)).pair
        (atZero_pr.comp (normalize_pr.comp .snd) .fst))).to₂
    · exact (Primrec.const _).pair ((Primrec.const _).pair window_pr)
    · exact (Primrec.const _).pair (((bin_pr 2).comp x y).pair (Box.add_pr.comp u v))
    · exact branch_pr .fst a b
    · exact (Primrec.const _).pair (((bin_pr 4).comp x y).pair (Box.mul_pr.comp u v))
    · exact (Primrec.const _).pair (((bin_pr 5).comp x y).pair (Box.mul_pr.comp u (Box.inv_pr.comp v)))
    · exact ((Primrec.const _).pair (snd.comp .snd)).to₂
    · exact ((Primrec.const _).pair (snd.comp .snd)).to₂

def compile (i t : ℕ) : Record := (recipeOps t).run (Expr.Compiler.normalize i)

theorem compile_pr : Primrec₂ compile :=
  ((Expr.Ops.uniform_run recipeOps_pr).comp .snd (normalize_pr.comp .fst)).to₂

theorem compile_spec (p : Expr) (t : ℕ) :
    compile p.code t = (tag p,(raw p).code,box t p) := by
  rw [compile,normalize_code,Expr.Ops.run_code]
  induction p with
  | nat n =>
    simp only [Expr.fold,recipeOps,raw,tag,box,freeze,← code_decode,Expr.substituteCode_spec]
  | var => rfl
  | add p q hp hq | mul p q hp hq | div p q hp hq =>
    rw [Expr.fold,hp,hq]; rfl
  | sub p q hp hq =>
    rw [Expr.fold,hp,hq]
    have hz : tag (p.sub q) = 0 := rfl
    by_cases ht : tag p = 0
    · simp only [recipeOps,branch,raw,hz,box,ht,ite_true]
      rfl
    · simp only [recipeOps,branch,raw,hz,box,ht,ite_false,kernelCode_spec]
  | sin p hp | exp p hp => rw [Expr.fold,hp]; rfl

theorem compile_decode (i t : ℕ) :
    compile i t = (tag (Expr.Compiler.decode i),(raw (Expr.Compiler.decode i)).code,
      box t (Expr.Compiler.decode i)) := by
  rw [← compile_spec,compile,compile,normalize_code,code_decode]

end Scalar.Series
