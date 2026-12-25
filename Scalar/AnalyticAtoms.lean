import Scalar.AnalyticPole

/-!
# Scalar arguments in the finite exponential expansion

The germ compiler accepts several variables. In the expansion of a
one-variable expression all arguments are themselves one-variable
expressions. Hence recursive queries can use their codes directly.
-/

namespace Scalar.Recognition
open Scalar.Germ Scalar.Right Filter
open scoped Topology

def Single (x : ℕ) := ∃ a : Expr, a.code = x

def Scalars (s : Terms) := ∀ u ∈ s, Single u.2.2.1 ∧ Single u.2.2.2
def ScalarFrac (f : Germ.Frac) := Scalars f.1 ∧ Scalars f.2

namespace Scalars

theorem zero : Single 0 := ⟨.nat 0,rfl⟩

theorem copies (n : ℕ) : Scalars (Germ.copies n) := by
  intro u hu
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hu
  exact ⟨zero,zero⟩

theorem plus {x y : ℕ} (h : Single x) (g : Single y) : Single (Germ.plus x y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  unfold Germ.plus
  split
  · exact zero
  · exact ⟨.add a b,rfl⟩

variable {s t : Terms}

theorem cross (hs : Scalars s) (ht : Scalars t) : Scalars (Germ.cross s t) := by
  intro u hu
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  exact ⟨plus (hs _ hx).1 (ht _ hy).1,plus (hs _ hx).2 (ht _ hy).2⟩

theorem append (hs : Scalars s) (ht : Scalars t) : Scalars (s ++ t) :=
  fun u hu ↦ (List.mem_append.mp hu).elim (hs u) (ht u)

theorem add {f g : Germ.Frac} (hf : ScalarFrac f) (hg : ScalarFrac g) :
    ScalarFrac (Germ.add f g) :=
  ⟨(hf.1.cross hg.2).append (hg.1.cross hf.2),hf.2.cross hg.2⟩

theorem mul {f g : Germ.Frac} (hf : ScalarFrac f) (hg : ScalarFrac g) :
    ScalarFrac (Germ.mul f g) := ⟨hf.1.cross hg.1,hf.2.cross hg.2⟩

theorem expand (a : Expr) : ScalarFrac (Germ.expand a.multi) := by
  induction a with
  | nat n => exact ⟨copies _,copies _⟩
  | var =>
    refine ⟨?_,copies _⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨zero,zero⟩
  | add a b ha hb => exact add ha hb
  | sub a b ha hb =>
    have hn : ScalarFrac ([(2,[],0,0)],Germ.copies 1) := by
      refine ⟨?_,copies _⟩
      intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨zero,zero⟩
    exact add ha (mul hn hb)
  | mul a b ha hb => exact mul ha hb
  | div a b ha hb => exact ⟨ha.1.cross hb.2,ha.2.cross hb.1⟩
  | exp a =>
    refine ⟨?_,copies _⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨⟨a,a.multi_code.symm⟩,zero⟩
  | sin a =>
    refine ⟨?_,copies _⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ⟨zero,⟨.sub (.nat 0) a,by simp [Expr.code,Germ.minus]; rfl⟩⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨zero,⟨a,a.multi_code.symm⟩⟩

end Scalars

def Short (d x : ℕ) := Single x ∧ ∀ t : ℝ, t ≠ 0 → Small (fun _ ↦ t) d x

def GoodAtom (d : ℕ) (u : Germ.Atom) := Short d u.2.2.1 ∧ Short d u.2.2.2

variable {d x y : ℕ} {a : Expr}

theorem Short.code (h : Short d x) : (Germ.read x).code = x := by
  obtain ⟨a,rfl⟩ := h.1
  rw [Germ.read_code]

theorem Short.multi (h : Short d x) : (Germ.read x).multi = readMulti x := by
  rw [← MExpr.code_injective.eq_iff,Expr.multi_code,h.code,(h.2 1 one_ne_zero).decode.1]

theorem Short.regular (h : Short d x) : (Germ.read x).Regular := by
  intro t ht
  have hh := (h.2 t ht).decode.2.1
  rwa [← h.multi,Expr.multi_defined] at hh

theorem Short.eval (h : Short d x) (t : ℝ) :
    realVal (fun _ ↦ t) x = (Germ.read x).eval t := by
  rw [realVal,← h.multi,Expr.multi_eval]

theorem Short.diff_lt (h : Short d x) (g : Short d y) (hn : x ≠ y) :
    depth ((Germ.read x).sub (Germ.read y)).multi < d := by
  have hpos : 0 < d := by
    by_cases hx : x = 0
    · exact (g.2 1 one_ne_zero).pos (fun hy ↦ hn (hx.trans hy.symm))
    · exact (h.2 1 one_ne_zero).pos hx
  rw [Expr.multi,depth,h.multi,g.multi]
  exact max_lt ((h.2 1 one_ne_zero).depth_lt hpos) ((g.2 1 one_ne_zero).depth_lt hpos)

theorem expand_good (ha : a.Regular) (u : Germ.Atom)
    (hu : u ∈ (Germ.expand a.multi).1 ++ (Germ.expand a.multi).2) :
    GoodAtom (depth a.multi) u := by
  have hs := Scalars.expand a
  have hu' := hs.1.append hs.2 u hu
  have hb (t : ℝ) (ht : t ≠ 0) := expand_spec a.multi ((Expr.multi_defined a (fun _ ↦ t)).mpr (ha t ht))
  have hv (t : ℝ) (ht : t ≠ 0) :
      Small (fun _ ↦ t) (depth a.multi) u.2.2.1 ∧ Small (fun _ ↦ t) (depth a.multi) u.2.2.2 :=
    (List.mem_append.mp hu).elim ((hb t ht).num u) ((hb t ht).den u)
  exact ⟨⟨hu'.1,fun t ht ↦ (hv t ht).1⟩,⟨hu'.2,fun t ht ↦ (hv t ht).2⟩⟩

end Scalar.Recognition
