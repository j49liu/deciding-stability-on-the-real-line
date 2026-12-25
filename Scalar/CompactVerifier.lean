import Scalar.CompactCertificate
import Scalar.CompactNormalize
import Scalar.CompactBracket

/-!
# Checking a certificate using one analytic identity and one strict inequality

The inequality bounds the norms of all exponential arguments and their
coefficients. The zero multiple of the identity in the guard ensures that
every divisor occurring in it has been certified nonzero at the root.
-/

namespace Scalar.Certificate

open Filter Expr.Compiler
open scoped Topology

abbrev Pair := ℕ × ℕ
abbrev Row := Pair × Pair
abbrev Table := List Row

def write (a : Expr × Expr) : Pair := (a.1.code,a.2.code)
noncomputable def read (a : Pair) := (decode a.1,decode a.2)

@[simp] theorem read_write (a : Expr × Expr) : read (write a) = a := by
  simp [read,write,decode_code]

noncomputable section

def sq (a : Pair) : Expr :=
  .add (.mul (read a).1 (read a).1) (.mul (read a).2 (read a).2)

def err (p : Row) : Expr :=
  let a := read p.1
  let b := read p.2
  let r := Expr.sub (.sub (.mul (.exp a.1) a.2.cosTerm) (.nat 1)) a.1
  let s := Expr.sub (.mul (.exp a.1) (.sin a.2)) a.2
  .sub (.mul b.1 r) (.mul b.2 s)

def cost (p : Row) : Expr := .add (sq p.1) (sq p.2)

def total (f : Row → Expr) (l : Table) : Expr :=
  l.foldr (fun p t => .add (f p) t) (.nat 0)

def identity (F G : Expr) (u : ℕ) (l : Table) : Expr :=
  .sub (.add (.mul F F) (total (fun p => sq p.1) l))
    (.add (.mul (decode u) G) (total err l))

def guard (F G : Expr) (u : ℕ) (l : Table) : Expr :=
  .add (.sub (.nat 1) (total cost l)) (.mul (.nat 0) (identity F G u l))

end

variable {x : ℝ} {F G : Expr} {u : ℕ} {l : Table}

theorem sq_eval (a : Pair) (x : ℝ) : (sq a).eval x = ‖value (read a) x‖ ^ 2 := by
  simp [sq,Expr.eval,Complex.sq_norm,Complex.normSq_apply,value]

theorem cost_eval (p : Row) (x : ℝ) :
    (cost p).eval x = ‖value (read p.1) x‖ ^ 2 + ‖value (read p.2) x‖ ^ 2 := by
  rw [cost, Expr.eval, sq_eval, sq_eval]

theorem err_eval (p : Row) (x : ℝ) :
    (err p).eval x = (value (read p.2) x *
      (Complex.exp (value (read p.1) x) - 1 - value (read p.1) x)).re := by
  simp [err, Expr.eval, Expr.cosTerm_eval, value, Complex.exp_re, Complex.exp_im]

theorem total_eval (f : Row → Expr) (l : Table) (x : ℝ) :
    (total f l).eval x = (l.map (fun p => (f p).eval x)).sum := by
  induction l with
  | nil => simp [total,Expr.eval]
  | cons p l ih =>
    rw [show total f (p :: l) = .add (f p) (total f l) from rfl]
    simp only [List.map_cons,List.sum_cons,Expr.eval,ih]

theorem total_defined {f : Row → Expr} (h : ∀ p ∈ l, (f p).Defined x) :
    (total f l).Defined x := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    exact ⟨h p List.mem_cons_self,ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem guard_eval (F G : Expr) (u : ℕ) (l : Table) (x : ℝ) :
    (guard F G u l).eval x = 1 - (total cost l).eval x := by
  simp [guard,Expr.eval]

theorem cost_nonneg (l : Table) (x : ℝ) : 0 ≤ (total cost l).eval x := by
  induction l with
  | nil => simp [total,Expr.eval]
  | cons p l ih =>
    rw [show total cost (p :: l) = .add (cost p) (total cost l) from rfl]
    rw [Expr.eval, cost_eval]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ih

theorem err_le {p : Row} (h : (cost p).eval x < 1) :
    (err p).eval x ≤ (sq p.1).eval x := by
  rw [cost_eval] at h
  let z := value (read p.1) x
  let b := value (read p.2) x
  have hz : ‖z‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  have hb : ‖b‖ ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  rw [err_eval,sq_eval]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (Complex.norm_exp_sub_one_sub_id_le hz)

theorem total_err_le (h : (total cost l).eval x < 1) :
    (total err l).eval x ≤ (total (fun p => sq p.1) l).eval x := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    change (cost p).eval x + (total cost l).eval x < 1 at h
    have hn : 0 ≤ (cost p).eval x := by rw [cost_eval]; positivity
    exact add_le_add (err_le (p := p) (by linarith [cost_nonneg l x]))
      (ih (by linarith))

theorem sound (hg : G.eval x = 0) (h : 0 < (guard F G u l).eval x)
    (hi : ∀ᶠ t in 𝓝 x, (identity F G u l).eval t = 0) : F.eval x = 0 := by
  rw [guard_eval,sub_pos] at h
  have he := hi.self_of_nhds
  simp only [identity,Expr.eval,hg,mul_zero,zero_add,sub_eq_zero] at he
  nlinarith [total_err_le h]

theorem complete (hc : Exists F G x) (hf : F.Defined x) (hg : G.Defined x) :
    ∃ (u : ℕ) (l : Table), (guard F G u l).Defined x ∧ 0 < (guard F G u l).eval x ∧
      ∀ᶠ t in 𝓝 x, (identity F G u l).eval t = 0 := by
  obtain ⟨n,L,R,u,hu,hr,he⟩ := hc
  let l := List.ofFn fun i => (write (L i),write (R i))
  have hv (p : Row) (hp : p ∈ l) : Regular (read p.1) x ∧ Regular (read p.2) x := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    simp only [read_write]
    exact ⟨(hr i).1,(hr i).2.1⟩
  have hs (a : Pair) (ha : Regular (read a) x) : (sq a).Defined x :=
    ⟨⟨ha.1,ha.1⟩,⟨ha.2,ha.2⟩⟩
  have ht (p : Row) (hp : p ∈ l) : (err p).Defined x := by
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hv p hp
    exact ⟨⟨hc,⟨⟨⟨ha,Expr.cosTerm_defined hb⟩,trivial⟩,ha⟩⟩,⟨hd,⟨⟨ha,hb⟩,hb⟩⟩⟩
  refine ⟨u.code,l,?_,?_,?_⟩
  · have hd : (decode u.code).Defined x := by rwa [decode_code]
    exact ⟨⟨trivial,total_defined fun p hp =>
        ⟨hs _ (hv p hp).1,hs _ (hv p hp).2⟩⟩,
      ⟨trivial,⟨⟨⟨hf,hf⟩,total_defined fun p hp => hs _ (hv p hp).1⟩,
        ⟨⟨hd,hg⟩,total_defined ht⟩⟩⟩⟩
  · have hl : (total cost l).eval x = 0 := by
      simp only [total_eval,l,List.map_ofFn,List.sum_ofFn]
      apply Finset.sum_eq_zero
      intro i _
      simp [cost_eval,(hr i).2.2.1,(hr i).2.2.2]
    rw [guard_eval,hl]
    norm_num
  · filter_upwards [he] with t ht
    simp only [identity,Expr.eval,sub_eq_zero,decode_code,total_eval,l,List.map_ofFn,
      List.sum_ofFn,Function.comp_apply,sq_eval,err_eval,read_write,← pow_two]
    exact ht

end Scalar.Certificate
