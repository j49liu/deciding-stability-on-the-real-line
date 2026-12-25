import Scalar.TubePlug
import Scalar.TubeProof

/-!
# Rules for tube bounds

Tags 0 through 4 stand for regularity, nonvanishing, strict positivity,
convergence to zero, and a positive power lower bound, respectively.
Every assertion includes regularity. Each rule checks only finite data.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Numeric Asymptotic
open scoped Topology

variable {d : ℕ} {c : Ang d} {a b : MExpr} {A B : Term d} {m n k : ℕ}

structure Need (c : Ang d) (k : ℕ) (A : Term d) : Prop where
  nz : k = 1 → ∀ᶠ p in tube c, A p ≠ 0
  pos : k = 2 → ∀ᶠ p in tube c, 0 < A p
  small : k = 3 → Tendsto A (tube c) (𝓝 0)
  large : k = 4 → Grows c A

def Holds (c : Ang d) (g : Goal) := Domain c g.2 ∧ Need c g.1 (value g.2)

theorem Need.congr (h : Need c k A) (he : A =ᶠ[tube c] B) : Need c k B := by
  refine ⟨fun hk => ?_,fun hk => ?_,fun hk => (h.small hk).congr' he,
    fun hk => (grows_iff he).mp (h.large hk)⟩
  · filter_upwards [h.nz hk,he] with p hp he'
    exact he' ▸ hp
  · filter_upwards [h.pos hk,he] with p hp he'
    exact he' ▸ hp

theorem Need.descend (hm : 0 < m) (h : Need c k (A ∘ retime m)) : Need c k A := by
  refine ⟨fun hk => (revtime hm (P := fun p => A p ≠ 0)).mp (h.nz hk),
    fun hk => (revtime hm (P := fun p => 0 < A p)).mp (h.pos hk),fun hk => ?_,
    fun hk => (grows_retime hm).mp (h.large hk)⟩
  intro s hs
  exact (revtime hm (P := fun p => A p ∈ s)).mp ((h.small hk).eventually hs)

theorem Need.retime (hm : 0 < m) (h : Need c k A) : Need c k (A ∘ Tubes.retime m) :=
  ⟨fun hk => (retime_tends hm).eventually (h.nz hk),
   fun hk => (retime_tends hm).eventually (h.pos hk),
   fun hk => (h.small hk).comp (retime_tends hm),fun hk => (grows_retime hm).mpr (h.large hk)⟩

theorem Need.nonzero (h : Need c k A) (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    ∀ᶠ p in tube c, A p ≠ 0 := by
  rcases hk with hk|hk|hk
  · exact h.nz hk
  · exact (h.pos hk).mono fun _ h => h.ne'
  · exact ((h.large hk).tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'

theorem Need.positive (h : Need c k A) (hk : k = 2 ∨ k = 4) : ∀ᶠ p in tube c, 0 < A p := by
  rcases hk with hk|hk
  · exact h.pos hk
  · exact (h.large hk).tendsto.eventually (eventually_gt_atTop 0)

def Permits (k : ℕ) (y : ℝ) := 0 < y ∨ ((k = 1 ∨ k = 3) ∧ y < 0)

def Sign (k : ℕ) (b : Box) := b.pos ∨ ((k = 1 ∨ k = 3) ∧ b.negSign)

theorem Sign.sound {x : ℝ} {b : Box} (h : Sign k b) (hc : b.Contains x) : Permits k x := by
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (hc.positive h)
  · exact Or.inr ⟨h,hc.negative h'⟩

theorem Sign.valid {b : Box} (h : Sign k b) : b.Valid :=
  h.elim And.left fun h => h.2.1

theorem Permits.complete {x : ℝ} {b : ℕ → Box} (h : Permits k x) (hb : Box.Converges b atTop x) :
    ∀ᶠ n in atTop, Sign k (b n) := by
  rcases h with h|⟨h,h'⟩
  · exact (hb.positive h).mono fun _ h => Or.inl h
  · exact (hb.negative h').mono fun _ h' => Or.inr ⟨h,h'⟩

theorem Permits.nz {x : ℝ} (h : Permits k x) : x ≠ 0 := by unfold Permits at h; grind

theorem Permits.pos {x : ℝ} (h : Permits k x) (hk : k = 2 ∨ k = 4) : 0 < x := by
  unfold Permits at h
  grind

def BasicRule (I : Identities) (W : RBox) (l : List Goal) (k : ℕ) (a : MExpr) : Prop :=
  (k = 0 ∧ ∀ b ∈ denoms a, (1,b) ∈ l) ∨
  (k = 3 ∧ (0,a) ∈ l ∧ I.test (W.length,a)) ∨
  (∃ n : ℕ, 0 < n ∧ (k,rescale n a) ∈ l) ∨
  (k = 0 ∧ ∃ n b, 0 < n ∧ (0,b) ∈ l ∧ a = rescale n b)

def ScaleRule (l : List Goal) (k : ℕ) (a : MExpr) : Prop :=
  ∃ m n b, a = monomial m n b ∧ (0,b) ∈ l ∧
  (k = 2 ∨
    (k = 3 ∧ ((b = .nat 0 ∧ m < n) ∨ (4,neg b) ∈ l)) ∨
    (k = 4 ∧ ((b = .nat 0 ∧ n < m) ∨ (4,b) ∈ l)))

def Prior (l : List Goal) (k : ℕ) (u : MExpr) (s : List MExpr) : Prop :=
  (2,u) ∈ l ∧ (k ≠ 3 ∨ (3,u) ∈ l) ∧ (k ≠ 4 ∨ (4,u) ∈ l) ∧
    ∀ e ∈ s, (2,e) ∈ l ∧ (3,e) ∈ l

def Corners (W : RBox) (k n : ℕ) (b : MExpr) (gs : List MExpr) : Prop :=
  Sign k (enclose b.code (axial W) n) ∧ ∀ g ∈ gs, (enclose g.code (axial W) n).Valid

def ChartRule (I : Identities) (C : ChartTests) (W : RBox) (l : List Goal)
    (k : ℕ) (a : MExpr) : Prop :=
  ∃ (u : MExpr) (s : List MExpr) (v b : MExpr) (gs : List MExpr) (n : ℕ),
    (0,a) ∈ l ∧ Prior l k u s ∧
    C.chartTest (W.length,s.length,v.code,b.code,gs.map MExpr.code) ∧
    Corners W k n b gs ∧ I.test (W.length,.sub a (.mul u (plug W.length s v)))

def rule (I : Identities) (C : ChartTests) : Rule := fun x =>
  BasicRule I x.1 x.2.1 x.2.2.1 x.2.2.2 ∨ ScaleRule x.2.1 x.2.2.1 x.2.2.2 ∨
    ChartRule I C x.1 x.2.1 x.2.2.1 x.2.2.2

end Scalar.Tail.Tubes
