import Scalar.RecurrenceTame
import Scalar.RecurrenceCover

/-!
# Certificates of visits to rational boxes

Each layer chooses a target for the old angles, a target for the new
angles, a signed component as clock, a rational velocity vector, a
horizon, an error tolerance, a margin and a grid resolution.
-/

namespace Scalar.Tail

open Numeric

abbrev Params := (RBox × RBox) × (ℕ × ℕ) × List QCode × QCode × QCode × QCode × ℕ

def target (a : Params) : RBox := a.1.1 ++ a.1.2

def Checks (chk : TubeChecks) (s : System) (g : List MExpr) (W : RBox) (a : Params) :=
  let U := a.1.1
  let Z := a.1.2
  let i := a.2.1.1
  let sign := a.2.1.2
  let p := a.2.2.1
  let H := a.2.2.2.1
  let ε := a.2.2.2.2.1
  let ρ := a.2.2.2.2.2.1
  let N := a.2.2.2.2.2.2
  i < g.length ∧ 0 < val H ∧ 0 < val ε ∧ 0 < val ρ ∧
    GridCover g.length Z p H ε ρ N ∧ chk.ok (guard s g i sign p ε U W)

def Certified (chk : TubeChecks) : System → RBox → Prop
  | [], U => U = []
  | g :: s, U => ∃ W a, U = target a ∧ Checks chk s g W a ∧ Certified chk s W

variable {s : System} {g : List MExpr} {chk : TubeChecks} {W U : RBox}
    {w z : List ℝ} {a : Params}

theorem Checks.step (h : Checks chk s g W a) (hw : Robust s W) :
    Robust (g :: s) (target a) := by
  rcases a with ⟨⟨U,Z⟩,⟨i,sign⟩,p,H,ε,ρ,N⟩
  obtain ⟨hi,hH,he,hr,hc,hok⟩ := h
  obtain ⟨hs,hu⟩ := chk.sound _ _ _ _ _ hok
  exact hw.step hs hi hH he hr hc.angular (uniform_estimates he hu)

theorem Certified.robust (h : Certified chk s W) : Robust s W := by
  induction s generalizing W with
  | nil => rw [Certified] at h; rw [h]; exact robust_nil
  | cons g s ih =>
    obtain ⟨U,a,rfl,h₁,h₂⟩ := h
    exact h₁.step (ih h₂)

theorem inBox_split (h : inBox (w++z) U) :
    ∃ W Z, U = W ++ Z ∧ inBox w W ∧ inBox z Z := by
  induction w generalizing U with
  | nil => exact ⟨[],U,rfl,.nil,h⟩
  | cons x w ih =>
    cases h with
    | cons hx h =>
      obtain ⟨W,Z,rfl,hw,hz⟩ := ih h
      exact ⟨_::W,Z,rfl,.cons hx hw,hz⟩

theorem Admissible.certified (h : Admissible s w) (chk : TubeChecks) (gen : PrefixGood chk s w)
    (hw : inBox w W) : Certified chk s W := by
  induction s generalizing w W with
  | nil =>
    rw [Admissible] at h
    rw [h] at hw
    cases hw
    rfl
  | cons g s ih =>
    obtain ⟨u,z,rfl,hz,hu,i,sign,v,hv⟩ := h
    rw [PrefixGood,List.take_left' hu.length] at gen
    obtain ⟨U,Z,rfl,hU,hZ⟩ := inBox_split hw
    have hx : ∃ y : Vec g.length, List.ofFn y = z := by
      generalize g.length = n at hz ⊢
      subst n
      exact ⟨z.get,List.ofFn_get _⟩
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨p,H,ε,ρ,N,hH,he,hr,hp,hc⟩ := grid_exists hv.independent hZ
    obtain ⟨W,hW,hok⟩ := hv.guard_complete hu gen.2.2 gen.1 gen.2.1 he hp hU
    exact ⟨W,((U,Z),(i,sign),p,H,ε,ρ,N),rfl,⟨hv.index,hH,he,hr,hc,hok⟩,ih hu gen.2.2 hW⟩

theorem Admissible.visits (h : Admissible s w) (chk : TubeChecks) (gen : PrefixGood chk s w)
    (hw : inBox w W) : Visits s W :=
  (h.certified chk gen hw).robust.visits

end Scalar.Tail
