import Scalar.AnalyticAtoms

/-! The finite expansion evaluated in the field of right germs. -/
noncomputable section
namespace Scalar.Recognition
open Scalar.Germ Scalar.Right Filter
open scoped Topology Classical

def On (z : K) (f : ℝ → ℂ) := ∃ hf : Smooth f, z = j (germ f hf)

namespace On
variable {z w : K} {f g : ℝ → ℂ}

theorem eq (hz : On z f) (hw : On w g) : z = w ↔ f =ᶠ[U] g := by
  obtain ⟨hf,rfl⟩ := hz
  obtain ⟨hg,rfl⟩ := hw
  exact j_injective.eq_iff.trans germ_eq

theorem mul (hz : On z f) (hw : On w g) : On (z*w) (fun x ↦ f x * g x) := by
  obtain ⟨hf,rfl⟩ := hz
  obtain ⟨hg,rfl⟩ := hw
  exact ⟨hf.mul hg,(map_mul j _ _).symm⟩

theorem add (hz : On z f) (hw : On w g) : On (z+w) (fun x ↦ f x + g x) := by
  obtain ⟨hf,rfl⟩ := hz
  obtain ⟨hg,rfl⟩ := hw
  exact ⟨hf.add hg,(map_add j _ _).symm⟩

theorem zero : On 0 (fun _ ↦ 0) := ⟨.const 0,(map_zero j).symm⟩
theorem one : On 1 (fun _ ↦ 1) := ⟨.const 1,(map_one j).symm⟩

theorem pow (hz : On z f) (n : ℕ) : On (z^n) (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hz

theorem eval {a : Expr} (ha : a.Regular) : On (j (elt ha)) (fun x ↦ a.eval x) :=
  ⟨smooth_eval ha,rfl⟩

end On

def readArg (x : ℕ) : A := if h : (Germ.read x).Regular then elt h else 0
def exponent (u : Germ.Atom) := readArg u.2.2.1 + readArg u.2.2.2 * I
def scalar (u : Germ.Atom) := j I ^ u.1 * X ^ u.2.1.length
def evaluate (s : Terms) (x : ℝ) := Germ.total (fun _ ↦ x) s
def sum (s : Terms) := Projection.total exponent scalar s

variable {d : ℕ} {u v : Germ.Atom} {l s : Terms} {a : Expr}

theorem exponent_eq (h : GoodAtom d u) :
    exponent u = elt h.1.regular + elt h.2.regular * I := by
  simp [exponent,readArg,h.1.regular,h.2.regular]

theorem exponent_elementary (h : GoodAtom d u) : Projection.Elementary (exponent u) :=
  ⟨_,_,_,_,exponent_eq h⟩

theorem scalar_mem (u : Germ.Atom) : scalar u ∈ M :=
  M.mul_mem (M.pow_mem (B_le_M I_mem_B) u.1) (M.pow_mem (B_le_M X_mem_B) u.2.1.length)

theorem same_iff (h : GoodAtom d u) (g : GoodAtom d v) :
    Projection.same exponent v u ↔
      Finite ((Germ.read u.2.2.1).sub (Germ.read v.2.2.1)) ∧
      Finite ((Germ.read u.2.2.2).sub (Germ.read v.2.2.2)) := by
  rw [Projection.same,exponent_eq h,exponent_eq g]
  exact real_pair h.1.regular h.2.regular g.1.regular g.2.regular

theorem const_prod (s : List ℕ) (x : ℝ) :
    (s.map (fun _ ↦ (x:ℂ))).prod = (x:ℂ)^s.length := by
  induction s with
  | nil => simp
  | cons n s ih => simp [pow_succ']

theorem on_atom (h : GoodAtom d u) :
    On (scalar u * j (Exp (exponent u))) (fun x ↦ Germ.val (fun _ ↦ x) u) := by
  have hi : On (j I) (fun _ ↦ Complex.I) := ⟨.const _,rfl⟩
  have hx : On X Complex.ofReal := ⟨_,rfl⟩
  have he : On (j (Exp (exponent u))) (fun x ↦ Complex.exp (arg (fun _ ↦ x) u)) := by
    have hm := (smooth_eval h.1.regular).add
      ((smooth_eval h.2.regular).mul (Smooth.const Complex.I))
    have hx : exponent u = germ _ hm := exponent_eq h
    simp only [arg,h.1.eval,h.2.eval,hx,exp_germ]
    exact ⟨hm.exp,rfl⟩
  simp only [scalar,Germ.val,const_prod]
  exact ((hi.pow _).mul (hx.pow _)).mul he

theorem on_sum (h : ∀ u ∈ s, GoodAtom d u) : On (sum s) (evaluate s) := by
  induction s with
  | nil => exact On.zero
  | cons u s ih =>
    have e := (on_atom (h u (by simp))).add (ih fun v hv ↦ h _ (List.mem_cons_of_mem _ hv))
    unfold evaluate
    simpa only [sum,Projection.total,evaluate,Germ.total,List.map_cons,List.sum_cons] using e

theorem field_test (ha : a.Regular)
    (hl : ∀ u ∈ l, GoodAtom d u) (hs : ∀ u ∈ s, GoodAtom d u) :
    sum l = j (elt ha) * sum s ↔
    ∀ᶠ x in U, evaluate l x = (a.eval x : ℂ) * evaluate s x :=
  (on_sum hl).eq ((On.eval ha).mul (on_sum hs))

theorem base_test (ha : a.Regular) :
    let l := (Germ.expand a.multi).1
    let s := (Germ.expand a.multi).2
    InBase a ↔ ∀ r ∈ s, sum (Projection.group exponent r l) =
      j (elt ha) * sum (Projection.group exponent r s) := by
  intro l s
  have h := expand_good ha
  have hl : ∀ u ∈ l, GoodAtom (depth a.multi) u := fun _ hx ↦ h _ (List.mem_append_left _ hx)
  have hs : ∀ u ∈ s, GoodAtom (depth a.multi) u := fun _ hx ↦ h _ (List.mem_append_right _ hx)
  have hb (t : ℝ) (ht : t ≠ 0) := expand_spec a.multi ((Expr.multi_defined a (fun _ ↦ t)).mpr (ha t ht))
  have hn : sum s ≠ 0 := by
    intro hz
    obtain ⟨x,hx,he⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
      (((on_sum hs).eq On.zero).mp hz)).exists
    exact (hb x (show 0 < x from hx).ne').nz he
  have he : sum l = j (elt ha) * sum s := by
    apply (field_test ha hl hs).mpr
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [Expr.multi_eval,evaluate,l,s] using (hb x (show 0 < x from hx).ne').eq
  exact (inBase_iff ha).trans (Projection.quotient_criterion exponent scalar
    (fun _ h' ↦ exponent_elementary (h _ h')) (fun _ _ ↦ scalar_mem _) hn he)

end Scalar.Recognition
