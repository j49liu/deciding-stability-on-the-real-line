import Scalar.GermSyntax
import Scalar.SchanuelExponents

/-!
# Germs as quotients of exponential sums

An atom stores a phase k, a list of variable indices, and codes of two real expressions a, b.
It represents a power of i times a monomial and exp(a + i b). Products add phases,
concatenate monomials and add the two components of their arguments. Natural constants use repetition.
Every argument introduced by a sine or exponential has smaller nesting
depth than its parent. A zero code for both summands is preserved to
give a recursion base when all arguments vanish syntactically.
-/

namespace Scalar.Germ

open Complex MExpr

/-- Exponential nesting, counting sine as one exponential gate. -/
def depth : MExpr → ℕ
  | .nat _ | .var _ => 0
  | .add a b | .sub a b | .mul a b | .div a b => max (depth a) (depth b)
  | .sin a | .exp a => depth a + 1

open Classical in
/-- Decoding is used only for semantics. The algorithm operates on codes. -/
noncomputable def readMulti (n : ℕ) : MExpr :=
  if h : ∃ a : MExpr, a.code = n then Classical.choose h else .var 0

@[simp] theorem readMulti_code (a : MExpr) : readMulti a.code = a := by
  have h : ∃ b : MExpr, b.code = a.code := ⟨a,rfl⟩
  unfold readMulti
  rw [dite_eq_left h]
  exact MExpr.code_injective (Classical.choose_spec h)

@[simp] theorem readMulti_zero : readMulti 0 = MExpr.nat 0 := by
  exact readMulti_code (.nat 0)

variable {r : Point}

noncomputable def realVal (r : Point) (n : ℕ) := (readMulti n).eval r

@[simp] theorem realVal_code (a : MExpr) : realVal r a.code = a.eval r := by simp [realVal]
@[simp] theorem realVal_zero : realVal r 0 = 0 := by simp [realVal, MExpr.eval]

/-- Computational representation of a sum of two argument codes. -/
def plus (x y : ℕ) := if x = 0 ∧ y = 0 then 0 else Nat.pair 2 (Nat.pair x y)
def minus (x y : ℕ) := Nat.pair 3 (Nat.pair x y)

theorem plus_code (a b : MExpr) : plus a.code b.code =
    if a.code = 0 ∧ b.code = 0 then 0 else (MExpr.add a b).code := rfl

theorem minus_code (a b : MExpr) : minus a.code b.code = (MExpr.sub a b).code := rfl

def Small (r : Point) (d n : ℕ) : Prop :=
  n = 0 ∨ ∃ a : MExpr, a.code = n ∧ a.Defined r ∧ depth a < d

theorem Small.mono {d n D} (h : Small r d n) (hd : d ≤ D) : Small r D n := by
  rcases h with h|⟨a,ha,hu,hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,ha,hu,hv.trans_le hd⟩

theorem Small.decode {d n : ℕ} (h : Small r d n) :
    (readMulti n).code = n ∧ (readMulti n).Defined r ∧ (n = 0 ∨ depth (readMulti n) < d) := by
  rcases h with rfl|⟨a,rfl,hu,hv⟩
  · rw [readMulti_zero]
    exact ⟨rfl,trivial,Or.inl rfl⟩
  · simpa using (show a.code = a.code ∧ a.Defined r ∧ (a.code = 0 ∨ depth a < d) from
      ⟨rfl,hu,Or.inr hv⟩)

theorem Small.depth_lt {d n : ℕ} (h : Small r d n) (hd : 0 < d) : depth (readMulti n) < d := by
  rcases h.decode.2.2 with rfl|hn
  · simpa [depth] using hd
  · exact hn

theorem Small.pos {d n : ℕ} (h : Small r d n) (hn : n ≠ 0) : 0 < d := by
  rcases h with h|⟨_,_,_,he⟩
  · contradiction
  · exact Nat.zero_lt_of_lt he

theorem Small.plus_spec {d x y : ℕ} (hx : Small r d x) (hy : Small r d y) :
    Small r d (plus x y) ∧ realVal r (plus x y) = realVal r x + realVal r y := by
  unfold plus
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨Or.inl rfl,by simp⟩
  · rename_i h
    have hd : 0 < d := by
      by_cases h₁ : x = 0
      · exact hy.pos fun h₂ => h ⟨h₁,h₂⟩
      · exact hx.pos h₁
    have he : Nat.pair 2 (Nat.pair x y) = (MExpr.add (readMulti x) (readMulti y)).code := by
      rw [MExpr.code,hx.decode.1,hy.decode.1]
    rw [he,realVal_code]
    exact ⟨Or.inr ⟨_,rfl,⟨hx.decode.2.1,hy.decode.2.1⟩,
      max_lt (hx.depth_lt hd) (hy.depth_lt hd)⟩,rfl⟩

abbrev Atom := ℕ × List ℕ × ℕ × ℕ
abbrev Terms := List Atom
abbrev Frac := Terms × Terms

def combine (u v : Atom) : Atom :=
  (u.1 + v.1,u.2.1 ++ v.2.1,plus u.2.2.1 v.2.2.1,plus u.2.2.2 v.2.2.2)
def cross (s t : Terms) : Terms := s.flatMap (fun u => t.map (combine u))
def copies (n : ℕ) : Terms := List.replicate n (0,[],0,0)
def atomSin (a : ℕ) : Frac := ([(1,[],0,minus 0 a),(3,[],0,a)], copies 2)
def atomExp (a : ℕ) : Frac := ([(0,[],a,0)], copies 1)
def fracNat (n : ℕ) : Frac := (copies n, copies 1)
def add (f g : Frac) : Frac := (cross f.1 g.2 ++ cross g.1 f.2, cross f.2 g.2)
def mul (f g : Frac) : Frac := (cross f.1 g.1, cross f.2 g.2)
def sub (f g : Frac) : Frac := add f (mul ([(2,[],0,0)], copies 1) g)
def div (f g : Frac) : Frac := mul f (g.2,g.1)

/-- The semantic decomposition follows arithmetic gates up to the first
sine or exponential gate. The implementation on codes will compute this
same decomposition by course-of-values recursion. -/
def expand : MExpr → Frac
  | .nat n => fracNat n
  | .var i => ([(0,[i],0,0)],copies 1)
  | .add a b => add (expand a) (expand b)
  | .sub a b => sub (expand a) (expand b)
  | .mul a b => mul (expand a) (expand b)
  | .div a b => div (expand a) (expand b)
  | .sin a => atomSin a.code
  | .exp a => atomExp a.code

noncomputable section

def arg (r : Point) (u : Atom) : ℂ := realVal r u.2.2.1 + (realVal r u.2.2.2 : ℂ) * I
def val (r : Point) (u : Atom) : ℂ :=
  I ^ u.1 * (u.2.1.map (fun j => (r j : ℂ))).prod * Complex.exp (arg r u)
def total (r : Point) (s : Terms) : ℂ := (s.map (val r)).sum

def Below (r : Point) (d : ℕ) (s : Terms) : Prop := ∀ u ∈ s, Small r d u.2.2.1 ∧ Small r d u.2.2.2

theorem Below.mono {s : Terms} {d D} (h : Below r d s) (hd : d ≤ D) : Below r D s :=
  fun u hu => ⟨(h u hu).1.mono hd,(h u hu).2.mono hd⟩

theorem copies_spec (r : Point) (n d : ℕ) : Below r d (copies n) ∧ total r (copies n) = n := by
  constructor
  · intro u hu
    obtain rfl := (List.mem_replicate.mp hu).2
    exact ⟨Or.inl rfl,Or.inl rfl⟩
  · simp [copies,total,val,arg,List.sum_replicate]

theorem combine_spec {d : ℕ} {u v : Atom}
    (hu : Small r d u.2.2.1 ∧ Small r d u.2.2.2) (hv : Small r d v.2.2.1 ∧ Small r d v.2.2.2) :
    (Small r d (combine u v).2.2.1 ∧ Small r d (combine u v).2.2.2) ∧
    val r (combine u v) = val r u * val r v := by
  obtain ⟨h₁,e₁⟩ := hu.1.plus_spec hv.1
  obtain ⟨h₂,e₂⟩ := hu.2.plus_spec hv.2
  have ha : arg r (combine u v) = arg r u + arg r v := by
    simp only [arg,combine,e₁,e₂,ofReal_add]
    ring
  refine ⟨⟨h₁,h₂⟩,?_⟩
  simp only [val,ha,exp_add]
  simp only [combine,pow_add,List.map_append,List.prod_append]
  ring

@[simp] theorem total_append (s t : Terms) : total r (s ++ t) = total r s + total r t := by
  simp [total]

private theorem total_combine {d : ℕ} {u : Atom} {t : Terms}
    (hu : Small r d u.2.2.1 ∧ Small r d u.2.2.2) (ht : Below r d t) :
    total r (t.map (combine u)) = val r u * total r t := by
  induction t with
  | nil => simp [total]
  | cons v t ih =>
    have hv := (combine_spec hu (ht v (List.mem_cons_self ..))).2
    have ht' : Below r d t := fun a h => ht a (List.mem_cons_of_mem _ h)
    change val r (combine u v) + total r (t.map (combine u)) = val r u * (val r v + total r t)
    rw [hv,ih ht',mul_add]

theorem cross_spec {d : ℕ} {s t : Terms} (hs : Below r d s) (ht : Below r d t) :
    Below r d (cross s t) ∧ total r (cross s t) = total r s * total r t := by
  constructor
  · intro w hw
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    exact (combine_spec (hs u hu) (ht v hv)).1
  · induction s with
    | nil => simp [total,cross]
    | cons u s ih =>
      have hs' : Below r d s := fun a h => hs a (List.mem_cons_of_mem _ h)
      have hmap := total_combine (hs u (List.mem_cons_self ..)) ht
      rw [show cross (u :: s) t = t.map (combine u) ++ cross s t from rfl,
          total_append,hmap,ih hs',show total r (u :: s) = val r u + total r s by simp [total]]
      ring


/-- A fraction representing a value with all component comparisons
of strictly lower depth except the trivial test at zero. -/
structure Rep (r : Point) (d : ℕ) (f : Frac) (x : ℂ) : Prop where
  num : Below r d f.1
  den : Below r d f.2
  nz : total r f.2 ≠ 0
  eq : total r f.1 = x * total r f.2

namespace Rep

variable {d D : ℕ} {f g : Frac} {x y : ℂ}

theorem mono (h : Rep r d f x) (hd : d ≤ D) : Rep r D f x :=
  ⟨h.num.mono hd,h.den.mono hd,h.nz,h.eq⟩

theorem nat (n : ℕ) : Rep r d (fracNat n) n := by
  refine ⟨(copies_spec r n d).1,(copies_spec r 1 d).1,?_,?_⟩ <;>
    simp [fracNat,(copies_spec r n d).2,(copies_spec r 1 d).2]

theorem add (hf : Rep r d f x) (hg : Rep r d g y) : Rep r d (add f g) (x + y) := by
  obtain ⟨a,ha⟩ := cross_spec hf.num hg.den
  obtain ⟨b,hb⟩ := cross_spec hg.num hf.den
  obtain ⟨c,hc⟩ := cross_spec hf.den hg.den
  refine ⟨?_,c,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (a u) (b u)
  · simpa only [Germ.add,hc] using mul_ne_zero hf.nz hg.nz
  · simp only [Germ.add,total_append,ha,hb,hc,hf.eq,hg.eq]
    ring

theorem mul (hf : Rep r d f x) (hg : Rep r d g y) : Rep r d (mul f g) (x * y) := by
  obtain ⟨a,ha⟩ := cross_spec hf.num hg.num
  obtain ⟨b,hb⟩ := cross_spec hf.den hg.den
  refine ⟨a,b,?_,?_⟩
  · simpa only [Germ.mul,hb] using mul_ne_zero hf.nz hg.nz
  · simp only [Germ.mul,ha,hb,hf.eq,hg.eq]
    ring

theorem sub (hf : Rep r d f x) (hg : Rep r d g y) : Rep r d (sub f g) (x - y) := by
  have hn : Rep r d ([(2,[],0,0)], copies 1) (-1) := by
    refine ⟨?_, (copies_spec r 1 d).1,?_,?_⟩
    · intro u hu
      simp at hu
      subst u
      exact ⟨Or.inl rfl,Or.inl rfl⟩
    · simp [(copies_spec r 1 d).2]
    · simp [total,copies,val,arg,Complex.I_sq]
  simpa [Germ.sub,sub_eq_add_neg] using hf.add (hn.mul hg)

theorem div (hf : Rep r d f x) (hg : Rep r d g y) (hy : y ≠ 0) : Rep r d (div f g) (x / y) := by
  have hi : Rep r d (g.2,g.1) y⁻¹ := by
    refine ⟨hg.den,hg.num,?_,?_⟩
    · simp only [hg.eq]
      exact mul_ne_zero hy hg.nz
    · simp [hg.eq,hy]
  simpa only [div_eq_mul_inv,Germ.div] using hf.mul hi

theorem exp (a : MExpr) (ha : a.Defined r) :
    Rep r (depth a + 1) (atomExp a.code) (Complex.exp (a.eval r)) := by
  refine ⟨?_,(copies_spec r 1 _).1,?_,?_⟩
  · intro u hu
    simp [atomExp] at hu
    subst u
    exact ⟨Or.inr ⟨a,rfl,ha,lt_add_one _⟩,Or.inl rfl⟩
  · simp [atomExp,(copies_spec r 1 (depth a + 1)).2]
  · simp [atomExp,copies,total,val,arg]

theorem sin (a : MExpr) (ha : a.Defined r) :
    Rep r (depth a + 1) (atomSin a.code) (Complex.sin (a.eval r)) := by
  have hsub : minus 0 a.code = (MExpr.sub (.nat 0) a).code := rfl
  refine ⟨?_,(copies_spec r 2 _).1,?_,?_⟩
  · intro u hu
    simp only [atomSin,hsub,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact ⟨Or.inl rfl,Or.inr ⟨.sub (.nat 0) a,rfl,⟨trivial,ha⟩,by simp [depth]⟩⟩
    · exact ⟨Or.inl rfl,Or.inr ⟨a,rfl,ha,lt_add_one _⟩⟩
  · simp [atomSin,(copies_spec r 2 (depth a + 1)).2]
  · have hi : I^3 = -I := by rw [pow_succ,Complex.I_sq]; ring
    simp [atomSin,copies,total,val,arg,hi,hsub,MExpr.eval,Complex.sin]
    ring

end Rep

theorem expand_spec (a : MExpr) (ha : a.Defined r) :
    Rep r (depth a) (expand a) (a.eval r) := by
  induction a with
  | nat n => simpa [MExpr.eval,expand,depth] using (Rep.nat (r := r) (d := 0) n)
  | var i =>
    refine ⟨?_,(copies_spec r 1 0).1,?_,?_⟩
    · intro u hu
      simp [expand] at hu
      subst u
      exact ⟨Or.inl rfl,Or.inl rfl⟩
    · simp [expand,(copies_spec r 1 0).2]
    · simp [expand,copies,total,val,arg,MExpr.eval]
  | add a b ia ib =>
    rw [MExpr.eval,ofReal_add]
    exact ((ia ha.1).mono (le_max_left _ _)).add ((ib ha.2).mono (le_max_right _ _))
  | sub a b ia ib =>
    rw [MExpr.eval,ofReal_sub]
    exact ((ia ha.1).mono (le_max_left _ _)).sub ((ib ha.2).mono (le_max_right _ _))
  | mul a b ia ib =>
    rw [MExpr.eval,ofReal_mul]
    exact ((ia ha.1).mono (le_max_left _ _)).mul ((ib ha.2).mono (le_max_right _ _))
  | div a b ia ib =>
    rw [MExpr.eval,ofReal_div]
    exact ((ia ha.1).mono (le_max_left _ _)).div ((ib ha.2.1).mono (le_max_right _ _))
      (by simpa using ha.2.2)
  | exp a _ => rw [MExpr.eval,ofReal_exp]; exact Rep.exp a ha
  | sin a _ => rw [MExpr.eval,ofReal_sin]; exact Rep.sin a ha

theorem total_zero_iff (a : MExpr) (ha : a.Defined r) :
    total r (expand a).1 = 0 ↔ a.eval r = 0 := by
  have h := expand_spec a ha
  simp [h.eq,h.nz]

end
end Scalar.Germ
