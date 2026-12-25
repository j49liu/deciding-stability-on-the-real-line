import Scalar.GermExpansion

/-!
# Grouping an expansion at a rational sample

At a rational sample all arguments are generated from Gaussian rationals
using arithmetic and exponentiation. Schanuel makes the exponentials of
distinct argument values linearly independent. When equality of arguments
is given by a fixed comparison, the coefficient of each group is the
evaluation of a polynomial in the input variables.
-/

noncomputable section
namespace Scalar.Germ

open Complex MvPolynomial MExpr

abbrev QPoint := ℕ → ℚ
def pt (q : QPoint) : Point := fun i => (q i : ℝ)
def gauss (q : QPoint) : ℕ → GaussQ := fun i => (q i : GaussQ)

theorem eval_generated (a : MExpr) (q : QPoint) : Generated (a.eval (pt q) : ℂ) := by
  induction a with
  | nat n => simp only [MExpr.eval,ofReal_natCast]; exact Generated.nat n
  | var i =>
    simp only [MExpr.eval,pt,ofReal_ratCast]
    exact Generated.coeff (SubfieldClass.ratCast_mem GaussQ (q i))
  | add a b ia ib => rw [MExpr.eval,ofReal_add]; exact ia.add ib
  | sub a b ia ib => rw [MExpr.eval,ofReal_sub]; exact ia.sub ib
  | mul a b ia ib => rw [MExpr.eval,ofReal_mul]; exact ia.mul ib
  | div a b ia ib => rw [MExpr.eval,ofReal_div]; exact ia.div ib
  | sin a ia => rw [MExpr.eval,ofReal_sin]; exact ia.sin
  | exp a ia => rw [MExpr.eval,ofReal_exp]; exact ia.exp

theorem arg_generated (q : QPoint) (u : Atom) : Generated (arg (pt q) u) :=
  (eval_generated _ q).add ((eval_generated _ q).mul Generated.imag)

theorem arg_eq (x : Point) (u v : Atom) : arg x u = arg x v ↔
    realVal x u.2.2.1 = realVal x v.2.2.1 ∧ realVal x u.2.2.2 = realVal x v.2.2.2 := by
  simp [arg,Complex.ext_iff]

def unitI : GaussQ := ⟨I,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton I)⟩

open Classical in
def grouped (q : QPoint) (s : Terms) (z : ℂ) : GaussQ :=
  (s.map (fun v => if z = arg (pt q) v then unitI ^ v.1 * (v.2.1.map (gauss q)).prod else 0)).sum

open Classical in
private theorem grouped_cons (q : QPoint) (u : Atom) (s : Terms) (z : ℂ) :
    grouped q (u :: s) z =
      (if z = arg (pt q) u then unitI ^ u.1 * (u.2.1.map (gauss q)).prod else 0) + grouped q s z := by
  simp [grouped]

theorem sum_groups (q : QPoint) (S : Finset ℂ) (s : Terms) (h : ∀ u ∈ s, arg (pt q) u ∈ S) :
    (∑ z : S, grouped q s z • Complex.exp z) = total (pt q) s := by
  classical
  induction s with
  | nil => simp [grouped,total]
  | cons u s ih =>
    have hu := h u (List.mem_cons_self ..)
    have hs : ∀ v ∈ s, arg (pt q) v ∈ S := fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [grouped_cons,add_smul,Finset.sum_add_distrib,ih hs]
    rw [Fintype.sum_eq_single (⟨arg (pt q) u,hu⟩ : S) (by
      intro z hz
      have hne : (z : ℂ) ≠ arg (pt q) u := fun e => hz (Subtype.ext e)
      simp [hne])]
    simp [IntermediateField.smul_def,unitI,total,val,Function.comp_def,gauss,pt]

theorem total_iff_grouped (sc : Schanuel) (q : QPoint) (s : Terms) :
    total (pt q) s = 0 ↔ ∀ u ∈ s, grouped q s (arg (pt q) u) = 0 := by
  classical
  let S := (s.map (arg (pt q))).toFinset
  have h (u : Atom) (hu : u ∈ s) : arg (pt q) u ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have hr (z : S) : ∃ u ∈ s, arg (pt q) u = (z : ℂ) :=
    List.mem_map.mp (List.mem_toFinset.mp z.property)
  rw [← sum_groups q S s h]
  constructor
  · intro he u hu
    have hi : LinearIndependent GaussQ (fun z : S => Complex.exp z) := by
      apply sc.exp_independent (z := fun z : S => (z : ℂ)) Subtype.val_injective
      intro z
      obtain ⟨v,_,heq⟩ := hr z
      exact heq ▸ arg_generated q v
    exact Fintype.linearIndependent_iff.mp hi (fun z => grouped q s z) he ⟨arg (pt q) u,h u hu⟩
  · intro hc
    apply Finset.sum_eq_zero
    intro z _
    obtain ⟨v,hv,he⟩ := hr z
    rw [← he,hc v hv,zero_smul]

/-- Count occurrences of each variable. -/
def powers : List ℕ → (ℕ →₀ ℕ)
  | [] => 0
  | i :: s => Finsupp.single i 1 + powers s

private theorem eval_powers (q : QPoint) (a : GaussQ) (l : List ℕ) :
    MvPolynomial.eval (gauss q) (monomial (powers l) a) = a * (l.map (gauss q)).prod := by
  induction l with
  | nil => simp [powers,monomial_zero']
  | cons i l ih =>
    rw [powers,monomial_single_add,pow_one,map_mul,eval_X,ih,List.map_cons,List.prod_cons]
    ring

/-- The polynomial associated with one equivalence class of arguments. -/
def block (eq : Atom → Atom → Bool) (u : Atom) : Terms → MvPolynomial ℕ GaussQ
  | [] => 0
  | v :: s =>
    (if eq u v then monomial (powers v.2.1) (unitI ^ v.1) else 0) + block eq u s

theorem block_eval (eq : Atom → Atom → Bool) (q : QPoint) (u : Atom) (s : Terms)
    (he : ∀ v ∈ s, eq u v = true ↔ arg (pt q) u = arg (pt q) v) :
    MvPolynomial.eval (gauss q) (block eq u s) = grouped q s (arg (pt q) u) := by
  induction s with
  | nil => simp [block,grouped]
  | cons v s ih =>
    have h := he v (List.mem_cons_self ..)
    have ht := ih fun w hw => he w (List.mem_cons_of_mem _ hw)
    rw [block,map_add,ht,grouped_cons]
    by_cases h₁ : eq u v = true
    · rw [ite_eq_left h₁,ite_eq_left (h.mp h₁),eval_powers]
    · rw [ite_eq_right h₁,ite_eq_right (mt h.mpr h₁),map_zero]

theorem total_iff_block (sc : Schanuel) (eq : Atom → Atom → Bool) (q : QPoint) (s : Terms)
    (he : ∀ u ∈ s, ∀ v ∈ s, eq u v = true ↔ arg (pt q) u = arg (pt q) v) :
    total (pt q) s = 0 ↔ ∀ u ∈ s, MvPolynomial.eval (gauss q) (block eq u s) = 0 := by
  rw [total_iff_grouped sc]
  exact forall_congr' fun u => forall_congr' fun hu => by rw [block_eval eq q u s (he u hu)]

end Scalar.Germ
