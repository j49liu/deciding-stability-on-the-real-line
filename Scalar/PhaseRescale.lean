import Scalar.PhaseWeight

/-! Clear a common denominator by dividing each phase and its speed. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s r : System} {w z u : List ℝ} {g : List MExpr} {a μ : MExpr}
  {v : Vec g.length} {M : Map s w r u}

def smaller (M : Map s w r u) (d : ℕ+) (a : MExpr) : MExpr := .div (M.on a) (.nat d)

theorem smaller_eval (M : Map s w r u) (d : ℕ+) (a : MExpr) (p : Point u.length) :
    value (smaller M d a) p = value a (M.pull p) / (d:ℝ) :=
  congrArg (· / (d:ℝ)) (M.value a p)

theorem smaller_rate (hm : Compatible M) (hs : Tower s w) (hr : Tower r u) (ha : Nice w a)
    (d : ℕ+) : ∀ᶠ p in tube u.get, value (rate r (smaller M d a)) p =
      value (rate s a) (M.pull p) / (d:ℝ) := by
  filter_upwards [hm.rate hs hr ha] with p hp
  rw [Function.comp_apply] at hp
  rw [← hp]
  simp [smaller,rate,Tail.along,value,MExpr.eval]
  field_simp

theorem smaller_nice (M : Map s w r u) (d : ℕ+) (ha : Nice w a) : Nice u (smaller M d a) :=
  (M.nice ha).div (.nat _ _) (Eventually.of_forall fun _ => by simp [value,MExpr.eval])

theorem Level.rescale (hl : Level s w g μ v) (hz : z.length = g.length)
    (hs : Tower s w) (hr : Tower r u) (hm : Compatible M) (d : ℕ+)
    (hsep : Safe r u (inv w μ ∘ M.pull)) :
    ∃ (b : List MExpr) (ν : MExpr) (v' : Vec b.length)
      (a : Attach M g b z (divided z d)), Level r u b ν v' ∧ a.d = d ∧
        ∀ p, value ν p = value μ (M.pull p) / (a.d : ℝ) := by
  let b := g.map (smaller M d)
  have he : b.length = g.length := List.length_map _
  let e : Fin g.length ≃ Fin b.length := finCongr he.symm
  let v' := fun i => v (e.symm i)
  have hget (i : Fin g.length) : b.get (e i) = smaller M d (g.get i) := by
    simp [e,b]
  have hr' : (divided z d).length = b.length := by simp [divided,hz,he]
  have hd : (d:ℝ) ≠ 0 := by positivity
  have der (i : Fin g.length) : ∀ᶠ p in tube u.get,
      value (rate r (b.get (e i))) p = value (rate s (g.get i)) (M.pull p) / (d:ℝ) := by
    rw [hget]
    exact smaller_rate hm hs hr (hl.nice i) d
  let A : Attach M g b z (divided z d) :=
    { hl := hz
      hr := hr'
      d := d
      idx := e
      center := by intro i; simp [e,divided,mul_div_cancel₀ _ hd]
      eq := by intro i p; rw [hget,smaller_eval,mul_div_cancel₀ _ hd]
      der := by
        intro i
        filter_upwards [der i] with p hp
        rw [hp,mul_div_cancel₀ _ hd] }
  let ν := smaller M d μ
  refine ⟨b,ν,v',A,?_,rfl,smaller_eval _ _ _⟩
  have hc : inv u ν = fun p => (d:ℝ) * (inv w μ ∘ M.pull) p := by
    funext p
    simp only [Function.comp_apply,inv,ν,smaller_eval,div_eq_mul_inv,mul_inv_rev,inv_inv]
  have hscale {F : Term u.length} (h : Slow u (inv w μ ∘ M.pull) F) : Slow u (inv u ν) F := by
    unfold Slow at *
    rw [hc]
    simpa only [mul_assoc,mul_zero] using! h.const_mul (d:ℝ)
  refine ⟨?_,smaller_nice _ _ hl.regular,?_,?_,
    ⟨hscale hsep.time,fun i => hscale (hsep.vel i)⟩,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hget]
    exact smaller_nice _ _ (hl.nice i)
  · filter_upwards [M.tends.eventually hl.pos] with p hp
    exact (smaller_eval M d μ p).symm ▸ div_pos hp (by positivity)
  · obtain ⟨i,σ,hσ,he⟩ := hl.choose
    refine ⟨e i,σ,hσ,?_⟩
    filter_upwards [M.tends.eventually he,der i] with p hp ht
    rw [ht,show ν = _ from rfl,smaller_eval,hp,mul_div_assoc]
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [v',Equiv.symm_apply_apply]
    apply ((hl.lim i).comp M.tends).congr'
    filter_upwards [der i] with p hp
    simp only [Function.comp_apply,ν,smaller_eval,hp,div_div_div_cancel_right₀ hd]
  · intro k hk
    have hke : (k ∘ e) ≠ 0 := fun h => hk (funext fun j => by
      obtain ⟨i,rfl⟩ := e.surjective j; exact congrFun h i)
    rw [← e.sum_comp]
    simpa [v',Function.comp_def] using hl.irr (k ∘ e) hke

end Scalar.Tail.Insertion
