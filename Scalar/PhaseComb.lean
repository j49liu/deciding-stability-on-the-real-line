import Scalar.PhaseReduce

/-! Integer combinations of phases modulo bounded functions. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s r : System} {w z : List ℝ} {g : List MExpr}
  {A B : Term w.length}

theorem Comb.bdd (s : System) (h : Bounded w.get A) : Comb s w A := by
  refine ⟨0, bounded_congr h (Eventually.of_forall fun p => ?_)⟩
  simp

theorem Comb.add (ha : Comb s w A) (hb : Comb s w B) : Comb s w (A+B) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨k+l,bounded_congr ((boundedSpace w.get).add_mem hk hl)
    (Eventually.of_forall fun p => ?_)⟩
  simp [add_mul,Finset.sum_add_distrib]; ring

theorem Comb.node_mul (s : System) (w : List ℝ) (i : Fin w.length) (n : ℤ) :
    Comb s w (fun p => (n:ℝ) * value (node s i) p) := by
  refine ⟨Pi.single i n,0,Eventually.of_forall fun p => ?_⟩
  simp [Pi.single_apply,ite_mul]

theorem Comb.congr (ha : Comb s w A) (he : A =ᶠ[tube w.get] B) : Comb s w B := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k,bounded_congr hk ?_⟩
  filter_upwards [he] with p hp; rw [hp]

theorem Comb.sum {ι : Type} [Fintype ι] {F : ι → Term w.length}
    (h : ∀ i, Comb s w (F i)) : Comb s w (fun p => ∑ i, F i p) := by
  classical
  suffices ∀ I : Finset ι, Comb s w (fun p => ∑ i ∈ I, F i p) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => exact Comb.bdd _ ⟨0,by simp⟩
  | insert i S hi ih =>
    apply ((h i).add ih).congr
    exact Eventually.of_forall fun p => by simp [hi]

theorem Comb.pull (ha : Comb s w A) (M : Map s w r z) :
    Comb r z (A ∘ M.pull) := by
  obtain ⟨k,hk⟩ := ha
  have h (i : Fin w.length) : Comb r z
      (fun p => (k i : ℝ) * value (node s i) (M.pull p)) := by
    apply (Comb.node_mul r z (M.index i) (k i * (M.degree i : ℕ))).congr
    filter_upwards [M.phase i] with p hp
    simp only [Map.pull,hp]; push_cast; ring
  apply ((Comb.bdd _ (bounded_comp hk M.tends)).add (Comb.sum h)).congr
  exact Eventually.of_forall fun p => by simp

theorem top_node (hs : Tower s w) (hz : z.length = g.length) (i : Fin g.length)
    (p : Point (w++z).length) :
    value (node (g::s) (top w hz i)) p = value (g.get i) (proj w z p) := by
  rw [node_top hs.len,trunc_value _ hs.len]

theorem Comb.top (hs : Tower s w) (hz : z.length = g.length) (i : Fin g.length) :
    Comb (g::s) (w++z) (value (g.get i) ∘ proj w z) := by
  apply (Comb.node_mul _ _ (Insertion.top w hz i) 1).congr
  exact Eventually.of_forall fun p => by simp [top_node hs]

theorem Comb.combine (ha : Comb s w A) (hb : Bounded w.get (B-A)) : Comb s w B :=
  ((Comb.bdd _ hb).add ha).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

end Scalar.Tail.Insertion
