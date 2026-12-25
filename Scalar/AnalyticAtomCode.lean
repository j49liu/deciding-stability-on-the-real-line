import Scalar.AnalyticAtomField

/-! Compiling each grouped identity into two real germ queries. -/
namespace Scalar.Recognition

open Scalar.Germ Scalar.Right Series Expr.Compiler Filter
open scoped Topology

def Codes (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : Expr, a.code = n ∧ a.Regular ∧ ∀ x, a.eval x = f x

abbrev PairCode := ℕ × ℕ

def ComplexCodes (p : PairCode) (f : ℝ → ℂ) : Prop :=
  Codes p.1 (fun x ↦ (f x).re) ∧ Codes p.2 (fun x ↦ (f x).im)

def times (x y : PairCode) : PairCode :=
  (bin 3 (bin 4 x.1 y.1) (bin 4 x.2 y.2),bin 2 (bin 4 x.1 y.2) (bin 4 x.2 y.1))
def scaled (x : ℕ) (p : PairCode) : PairCode := (bin 4 x p.1,bin 4 x p.2)
def plusPair (x y : PairCode) : PairCode := (bin 2 x.1 y.1,bin 2 x.2 y.2)
def diffPair (x y : PairCode) : PairCode := (bin 3 x.1 y.1,bin 3 x.2 y.2)
def phase (n : ℕ) : PairCode := ((digit 0 2 n).code,(digit 1 3 n).code)
def atomCode (u : Germ.Atom) : PairCode :=
  times (phase u.1)
    (scaled (bin 4 (monomial u.2.1.length).code (Nat.pair 7 u.2.2.1))
      (cosCode u.2.2.2,Nat.pair 6 u.2.2.2))
def sumCode (s : Terms) := s.foldr (fun u p ↦ plusPair (atomCode u) p) ((0,0) : PairCode)
def groupCode (x : ℕ) (l s : Terms) := diffPair (sumCode l) (scaled x (sumCode s))

namespace Codes

variable {n m : ℕ} {f g : ℝ → ℝ}

theorem add (h : Codes n f) (k : Codes m g) : Codes (bin 2 n m) (fun x ↦ f x + g x) := by
  obtain ⟨a,rfl,ha,he⟩ := h
  obtain ⟨b,rfl,hb,hg⟩ := k
  exact ⟨.add a b,rfl,fun x hx ↦ ⟨ha x hx,hb x hx⟩,by simp [Expr.eval,he,hg]⟩

theorem sub (h : Codes n f) (k : Codes m g) : Codes (bin 3 n m) (fun x ↦ f x - g x) := by
  obtain ⟨a,rfl,ha,he⟩ := h
  obtain ⟨b,rfl,hb,hg⟩ := k
  exact ⟨.sub a b,rfl,fun x hx ↦ ⟨ha x hx,hb x hx⟩,by simp [Expr.eval,he,hg]⟩

theorem mul (h : Codes n f) (k : Codes m g) : Codes (bin 4 n m) (fun x ↦ f x * g x) := by
  obtain ⟨a,rfl,ha,he⟩ := h
  obtain ⟨b,rfl,hb,hg⟩ := k
  exact ⟨.mul a b,rfl,fun x hx ↦ ⟨ha x hx,hb x hx⟩,by simp [Expr.eval,he,hg]⟩

end Codes

namespace ComplexCodes

variable {p q : PairCode} {f g : ℝ → ℂ}
theorem add (h : ComplexCodes p f) (k : ComplexCodes q g) :
    ComplexCodes (plusPair p q) (fun x ↦ f x + g x) := ⟨h.1.add k.1,h.2.add k.2⟩
theorem sub (h : ComplexCodes p f) (k : ComplexCodes q g) :
    ComplexCodes (diffPair p q) (fun x ↦ f x - g x) := ⟨h.1.sub k.1,h.2.sub k.2⟩
theorem mul (h : ComplexCodes p f) (k : ComplexCodes q g) :
    ComplexCodes (times p q) (fun x ↦ f x * g x) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩
theorem scale {n : ℕ} {u : ℝ → ℝ} (h : ComplexCodes p f) (k : Codes n u) :
    ComplexCodes (scaled n p) (fun x ↦ (u x : ℂ) * f x) := by
  simp [ComplexCodes]
  exact ⟨k.mul h.1,k.mul h.2⟩
end ComplexCodes

theorem phase_sound (n : ℕ) : ComplexCodes (phase n) (fun _ ↦ Complex.I^n) := by
  have h4 : Complex.I ^ 4 = 1 := by norm_num [pow_succ]
  have he : Complex.I^n = Complex.I^(n % 4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4,pow_add,pow_mul,h4,one_pow,mul_one]
  refine ⟨⟨_,rfl,fun x _ ↦ (digit_spec 0 2 n).2 x,?_⟩,
    ⟨_,rfl,fun x _ ↦ (digit_spec 1 3 n).2 x,?_⟩⟩ <;>
    have h : n%4 < 4 := Nat.mod_lt n (by decide)
  all_goals rw [he]; interval_cases hm : n % 4 <;> norm_num [digit,hm,Expr.eval,pow_succ]

private theorem cis_codes {n : ℕ} {b : Expr} (h : b.Regular) (he : b.code = n) :
    ComplexCodes (cosCode n,Nat.pair 6 n) (fun x ↦ Complex.exp ((b.eval x : ℂ) * Complex.I)) := by
  subst n
  simp only [ComplexCodes,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  refine ⟨⟨b.cosTerm,rfl,fun x hx ↦ Expr.cosTerm_defined (h x hx),?_⟩,
    ⟨.sin b,rfl,fun x hx ↦ h x hx,?_⟩⟩
  · simp [Expr.cosTerm_eval,-Complex.ofReal_sin,-Complex.ofReal_cos]
  · simp [Expr.eval,-Complex.ofReal_sin,-Complex.ofReal_cos]

theorem atom_sound {u : Germ.Atom} {d : ℕ} (h : GoodAtom d u) :
    ComplexCodes (atomCode u) (fun x ↦ Germ.val (fun _ ↦ x) u) := by
  let a := Germ.read u.2.2.1

  let k := u.2.1.length
  have hp : Codes (monomial k).code (fun x ↦ x^k) :=
    ⟨_,rfl,fun x _ ↦ (monomial_spec _ x).1,fun x ↦ (monomial_spec _ x).2⟩
  have ha : Codes (Nat.pair 7 u.2.2.1) (fun x ↦ Real.exp (a.eval x)) :=
    ⟨.exp a,by rw [Expr.code,h.1.code],fun x hx ↦ h.1.regular x hx,fun _ ↦ rfl⟩
  have hb := cis_codes h.2.regular h.2.code
  have he := (phase_sound u.1).mul (hb.scale (hp.mul ha))
  simpa only [a,k,atomCode,Germ.val,const_prod,arg,h.1.eval,h.2.eval,Complex.exp_add,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp,mul_assoc] using he

theorem sum_sound {s : Terms} {d : ℕ} (h : ∀ u ∈ s, GoodAtom d u) :
    ComplexCodes (sumCode s) (evaluate s) := by
  induction s with
  | nil => exact ⟨⟨.nat 0,rfl,fun _ _ ↦ trivial,by simp [Expr.eval,evaluate,Germ.total]⟩,
      ⟨.nat 0,rfl,fun _ _ ↦ trivial,by simp [Expr.eval,evaluate,Germ.total]⟩⟩
  | cons u s ih =>
    have h' := (atom_sound (h u (by simp))).add (ih fun _ hv ↦ h _ (List.mem_cons_of_mem _ hv))
    unfold evaluate
    simpa only [sumCode,List.foldr_cons,evaluate,Germ.total,List.map_cons,List.sum_cons] using h'

theorem group_sound {l s : Terms} {d : ℕ} {a : Expr} (ha : a.Regular)
    (hl : ∀ u ∈ l, GoodAtom d u) (hs : ∀ u ∈ s, GoodAtom d u) :
    ComplexCodes (groupCode a.code l s) (fun x ↦ evaluate l x - a.eval x * evaluate s x) :=
  (sum_sound hl).sub ((sum_sound hs).scale ⟨a,rfl,ha,fun _ ↦ rfl⟩)

end Scalar.Recognition
