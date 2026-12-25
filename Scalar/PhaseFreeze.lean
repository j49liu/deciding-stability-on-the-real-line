import Scalar.PhaseFast

/-! Realizing the frozen term in the original expression language. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s : System} {w z : List ℝ} {g : List MExpr} {a μ : MExpr}
  {v : Vec g.length} {chk : TubeChecks}

def fixAt (w z : List ℝ) (b : Fin (w++z).length → ℚ) : ℕ → MExpr
  | 0 => .var 0
  | i+1 => if hi : i < (w++z).length then
      if i < w.length then .var (i+1) else rational (rationalCode (b ⟨i,hi⟩)) else .nat 0

def frozen (w z : List ℝ) (b : Fin (w++z).length → ℚ) (x : Ang w.length) : Ang (w++z).length :=
  fun i => if hi : i.val < w.length then x ⟨i,hi⟩ else b i

theorem fixed_eval (w z : List ℝ) (b : Fin (w++z).length → ℚ) (p : Point w.length) (i : ℕ) :
    (fixAt w z b i).eval (env p) = env (p.1,frozen w z b p.2) i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i < w.length + z.length <;> by_cases h' : i < w.length <;>
      simp [fixAt,h,h',frozen,env,MExpr.eval]

theorem fixed_reg (w z : List ℝ) (b : Fin (w++z).length → ℚ) (p : Point w.length) (i : ℕ) :
    (fixAt w z b i).Defined (env p) := by
  cases i with
  | zero => trivial
  | succ i =>
    rw [fixAt]
    split
    · split
      · trivial
      · exact rational_defined _ _
    · trivial

theorem frozen_tame {k : ℕ} {F : Term (w++z).length} (b : Fin (w++z).length → ℚ)
    (hf : Tame (frozen w z b w.get) k F) :
    Tame w.get k (fun p => F (p.1,frozen w z b p.2)) := by
  have hc : Continuous (frozen w z b) := by
    apply continuous_pi
    intro i
    unfold frozen
    split <;> fun_prop
  refine pull_tame hf (hc.tendsto w.get) ?_ ?_
  · intro i; unfold frozen; split
    · exact .sinAngle _
    · exact (TameWithin.rat _).sin ⟨_,Eventually.of_forall fun _ => le_rfl⟩
  · intro i; unfold frozen; split
    · exact .cosAngle _
    · exact (TameWithin.rat _).cos ⟨_,Eventually.of_forall fun _ => le_rfl⟩

theorem freeze_bounded (ha : Nice (w++z) a) {k : ℕ} (hf : Tame (w++z).get k (value a))
    (hb : ∀ i ∈ indices w z, Bounded (w++z).get
      (Asymptotic.along (turn (axis i)) (value a))) :
    ∃ b, Nice w b ∧ Bounded (w++z).get (value a - value b ∘ proj w z) := by
  let J := indices w z
  let c := (w++z).get
  have h0 : replace J c c = c := by ext i; simp [replace]
  have ht : Tendsto (fun b => replace J b c) (𝓝 c) (𝓝 c) := by
    simpa only [Function.comp_def,h0,id] using!
      ((continuous_replace J).comp (continuous_id.prodMk (continuous_const (y := c)))).tendsto c
  obtain ⟨b,hb,hs,hd⟩ := rational_near ((replace_variation hf J hb).and (ht.eventually ha.near))
  have eq (x : Ang (w++z).length) :
      replace J (fun i => b i) x = frozen w z b (proj w z (0,x)).2 := by
    funext i
    by_cases h : i.val < w.length <;> simp [replace,J,indices,frozen,h,proj,not_le.mpr]
  have eq' : replace J (fun i => b i) c = frozen w z b w.get := by
    rw [eq]; congr 1
    funext i; simp [c,proj,List.getElem_append_left]
  rw [eq'] at hs hd
  refine ⟨sub (fixAt w z b) a,⟨?_,?_⟩,?_⟩
  · refine sub_tame (w := w++z) ?_ ha.1 ?_
    · intro i
      cases i with
      | zero => simp [fixAt,denoms]
      | succ i =>
        rw [fixAt]
        split
        · split
          · simp [denoms]
          · exact (TameExpr.rational _).den
        · simp [denoms]
    · intro t ht
      obtain ⟨m,hm⟩ := hs t ht
      exact ⟨m,(frozen_tame b hm).congr (Eventually.of_forall fun p =>
        (sub_eval (fixed_eval w z b p) t).symm)⟩
  · have hc : Continuous (frozen w z b) := by
      apply continuous_pi; intro i; unfold frozen; split <;> fun_prop
    have hm : Tendsto (fun p : Point w.length => (p.1,frozen w z b p.2))
        (tube w.get) (tube (frozen w z b w.get)) :=
      tendsto_fst.prodMk ((hc.tendsto w.get).comp tendsto_snd)
    filter_upwards [hm.eventually hd] with p hp
    exact (sub_defined (fixed_eval w z b p) (fixed_reg w z b p) _).mpr hp
  · convert hb using 1
    funext p
    simp only [Function.comp_apply,Pi.sub_apply,value,eq,sub_eval (fixed_eval w z b (proj w z p))]
    rfl

end Scalar.Tail.Insertion
