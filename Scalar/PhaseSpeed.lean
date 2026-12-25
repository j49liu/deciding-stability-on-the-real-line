import Scalar.PhaseSubstitute

/-! Normalization by a signed speed and comparison with a slower scale. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology

variable {s r : System} {w z : List ℝ} {g : List MExpr} {a b : MExpr}

def rate (s : System) (a : MExpr) := Tail.along (velocity s) a
def speed (s : System) (i : ℕ) := (velocity s).getD i (.nat 0)

def Slow (w : List ℝ) (L F : Term w.length) : Prop :=
  Tendsto (fun p => L p * F p) (tube w.get) (𝓝 0)

structure Safe (s : System) (w : List ℝ) (L : Term w.length) : Prop where
  time : Slow w L (fun p => p.1⁻¹)
  vel : ∀ i : Fin w.length, Slow w L (value (speed s i))

def inv (w : List ℝ) (a : MExpr) : Term w.length := fun p => (value a p)⁻¹

/-- The bound with weight L is vacuous for L=0. For L=1/μ it expresses
the separation needed to reattach the faster block with clock μ. -/
structure Level (s : System) (w : List ℝ) (g : List MExpr) (μ : MExpr)
    (v : Vec g.length) : Prop where
  nice : ∀ i : Fin g.length, Nice w (g.get i)
  regular : Nice w μ
  pos : ∀ᶠ p in tube w.get, 0 < value μ p
  choose : ∃ i : Fin g.length, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ᶠ p in tube w.get, value μ p = σ * value (rate s (g.get i)) p
  safe : Safe s w (inv w μ)
  lim : ∀ i : Fin g.length, Tendsto (fun p => value (rate s (g.get i)) p / value μ p)
    (tube w.get) (𝓝 (v i))
  irr : Nonresonant v

inductive Tower : System → List ℝ → Prop
  | empty : Tower [] []
  | step {s : System} {w z : List ℝ} {g : List MExpr} {μ : MExpr} {v : Vec g.length}
      (h : Tower s w) (hl : Level s w g μ v) (hz : z.length = g.length) : Tower (g::s) (w++z)

theorem Tower.len (hs : Tower s w) : w.length = dim s := by
  induction hs <;> simp [dim, *]

theorem getD_mem {α} (l : List α) (i : ℕ) (a : α) (hi : i < l.length) : l.getD i a ∈ l := by
  simp [List.getD_eq_getElem?_getD,hi]

theorem speed_mem (hs : w.length = dim s) (i : Fin w.length) : speed s i ∈ velocity s :=
  getD_mem _ _ _ (by rw [velocity_length,← hs]; exact i.isLt)

theorem Level.block {μ : MExpr} {v : Vec g.length} (h : Level s w g μ v)
    (hw : w.length = dim s) : ∃ i sign, Block s g w i sign v := by
  obtain ⟨i,σ,hσ,he⟩ := h.choose
  let sign : ℕ := if σ = 1 then 0 else 1
  have hc : ∀ᶠ p in tube w.get, (clock (lastVelocity s g) i sign).eval
      (point p.1 (List.ofFn p.2)) = value μ p := by
    filter_upwards [he] with p hp
    rw [hp,point_env]
    have hi : i.val < (lastVelocity s g).length := by rw [lastVelocity_length]; exact i.isLt
    rcases hσ with rfl|rfl <;> norm_num [clock,sign,hi,lastVelocity,value,rate,MExpr.eval]
  refine ⟨i,sign,i.isLt,h.irr,?_,?_,?_,?_⟩
  · have h' : ∀ᶠ p in tube w.get, ∀ i : Fin g.length, (g.get i).Defined (env p) :=
      eventually_all.mpr fun j => (h.nice j).2
    filter_upwards [h'] with p hp
    rw [regularOn,point_env]
    exact List.forall_mem_iff_get.mpr hp
  · have ht : Tendsto (fun p => inv w μ p * p.1⁻¹) (tube w.get) (𝓝 0) := h.safe.time
    filter_upwards [hc,h.pos,ht.eventually (gt_mem_nhds zero_lt_one)] with p hp hm h1
    rw [hp,one_div]
    rwa [inv,← div_eq_inv_mul,div_lt_iff₀ hm,one_mul] at h1
  · intro ε hε
    have h' := eventually_all.mpr fun j => Metric.tendsto_nhds.mp (h.lim j) ε hε
    filter_upwards [h',hc] with p hp he
    intro j
    rw [he,rates,point_env]
    simpa [Real.dist_eq] using! hp j
  · intro ε hε
    have h' := eventually_all.mpr fun j => Metric.tendsto_nhds.mp (h.safe.vel j) ε hε
    filter_upwards [h',hc] with p hp he
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
    rw [he,point_env,div_eq_inv_mul]
    simpa [Real.dist_eq,inv,value,speed,List.getD_eq_getElem?_getD,hj] using
      hp ⟨j,by rwa [hw,← velocity_length]⟩

theorem Tower.adm (hs : Tower s w) : Admissible s w := by
  induction hs with
  | empty => rfl
  | step hs h hz ih =>
    obtain ⟨i,sign,hb⟩ := h.block hs.len
    exact ⟨_,_,rfl,hz,ih,i,sign,_,hb⟩

theorem Nice.rat (w : List ℝ) (q : ℚ) : Nice w (rational (rationalCode q)) :=
  ⟨.rational _,Eventually.of_forall fun _ => rational_defined _ _⟩

theorem Nice.nat (w : List ℝ) (m : ℕ) : Nice w (.nat m) := ⟨.nat _,Eventually.of_forall fun _ => trivial⟩

theorem Nice.time (w : List ℝ) : Nice w (.var 0) := ⟨.time,Eventually.of_forall fun _ => trivial⟩

theorem Nice.sub (ha : Nice w a) (hb : Nice w b) : Nice w (.sub a b) :=
  ⟨ha.1.sub hb.1,Eventually.and ha.2 hb.2⟩

theorem Nice.mul (ha : Nice w a) (hb : Nice w b) : Nice w (.mul a b) :=
  ⟨ha.1.mul hb.1,Eventually.and ha.2 hb.2⟩

theorem Nice.div (ha : Nice w a) (hb : Nice w b)
    (hn : ∀ᶠ p in tube w.get, value b p ≠ 0) : Nice w (.div a b) :=
  ⟨ha.1.div hb.1 hn,Eventually.and ha.2 (Eventually.and hb.2 hn)⟩

end Scalar.Tail.Insertion
