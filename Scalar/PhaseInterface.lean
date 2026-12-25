import Scalar.RecurrenceTame
import Scalar.FastVariation

/-! The data needed to lift one more sine gate. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology

def phases : System → List MExpr
  | [] => []
  | g :: s => phases s ++ g.map (truncate (dim s))
theorem phases_length (s : System) : (phases s).length = dim s
    := by induction s <;> simp [phases,dim, *]
def node (s : System) (i : ℕ) : MExpr := (phases s).getD i (.nat 0)
def value {n : ℕ} (a : MExpr) (p : Point n) := a.eval (env p)
def Defined (w : List ℝ) (a : MExpr) := ∀ᶠ p in tube w.get, a.Defined (env p)
def Nice (w : List ℝ) (a : MExpr) := TameExpr a w ∧ Defined w a
structure Valid (chk : TubeChecks) (s : System) (w : List ℝ) : Prop where
  gen : chk.Good w
  adm : Admissible s w
  pre : PrefixGood chk s w
  phase : ∀ i : Fin w.length, Nice w (node s i)
  sign : ∀ a, Nice w a → (∀ᶠ p in tube w.get, value a p = 0) ∨
    (∀ᶠ p in tube w.get, value a p > 0) ∨ (∀ᶠ p in tube w.get, value a p < 0)
structure Map (s : System) (w : List ℝ) (r : System) (z : List ℝ) where
  index : Fin w.length → Fin z.length
  degree : Fin w.length → ℕ+
  center : ∀ i, w.get i = (degree i : ℝ) * z.get (index i)
  phase : ∀ i : Fin w.length, ∀ᶠ p in tube z.get, value (node s i) (p.1,fun j => (degree j : ℝ) * p.2 (index j)) =
     (degree i : ℝ) * value (node r (index i)) p
def Map.pull (M : Map s w r z) (p : Point z.length) : Point w.length :=
  (p.1,fun i => (M.degree i : ℝ) * p.2 (M.index i))
def Comb (s : System) (w : List ℝ) (F : Term w.length) :=
  ∃ k : Fin w.length → ℤ, Bounded w.get (fun p => F p - ∑ i, (k i : ℝ) * value (node s i) p)
structure Engine (chk : TubeChecks) where
  sound : System → List ℝ → Prop
  valid : ∀ s w, sound s w → Valid chk s w
  empty : sound [] []
  insert : ∀ s w, sound s w → ∀ a, Nice w a →
    ∃ r z, sound r z ∧ ∃ M : Map s w r z, Comb r z (value a ∘ M.pull)

variable {s r r' : System} {w z z' : List ℝ}

def Map.angle (M : Map s w r z) (x : Ang z.length) : Ang w.length :=
  fun i => (M.degree i : ℝ) * x (M.index i)

theorem Map.limit (M : Map s w r z) : Tendsto M.angle (𝓝 z.get) (𝓝 w.get) := by
  have he : M.angle z.get = w.get := funext fun i => (M.center i).symm
  exact he ▸ (show Continuous M.angle by unfold angle; fun_prop).tendsto z.get

theorem Map.tends (M : Map s w r z) : Tendsto M.pull (tube z.get) (tube w.get) :=
  tendsto_fst.prodMk (M.limit.comp tendsto_snd)

theorem multiples {n : ℕ} (c : Ang n) (i : Fin n) (m : ℕ) :
    Tame c 0 (fun p => Real.sin (m * p.2 i)) ∧ Tame c 0 (fun p => Real.cos (m * p.2 i)) := by
  induction m with
  | zero =>
    simpa using! And.intro (TameWithin.zero (c := c) (S := Set.univ) (h := 0))
      (TameWithin.rat (c := c) (S := Set.univ) (h := 0) 1)
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,Real.sin_add,Real.cos_add]
    exact ⟨(ih.1.mul (.cosAngle i)).add (ih.2.mul (.sinAngle i)),
      (ih.2.mul (.cosAngle i)).sub (ih.1.mul (.sinAngle i))⟩

theorem Map.tame (M : Map s w r z) {h : ℕ} {F : Term w.length} (hf : Tame w.get h F) :
    Tame z.get h (F ∘ M.pull) :=
  pull_tame hf M.limit (fun i => (multiples z.get (M.index i) (M.degree i)).1) (fun i => (multiples z.get (M.index i) (M.degree i)).2)

def Map.refl (s : System) (w : List ℝ) : Map s w s w where
  index := id
  degree := fun _ => 1
  center := by simp
  phase := by simp

def Map.trans (M : Map s w r z) (N : Map r z r' z') : Map s w r' z' where
  index := N.index ∘ M.index
  degree := fun i => M.degree i * N.degree (M.index i)
  center := by intro i; rw [M.center,N.center]; simp [mul_assoc]
  phase := by
    intro i
    filter_upwards [N.tends.eventually (M.phase i),N.phase (M.index i)] with p hp hq
    simp only [pull,hq] at hp
    simpa [mul_assoc] using hp

end Scalar.Tail.Insertion
