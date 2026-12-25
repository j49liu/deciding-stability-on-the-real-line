import Scalar.PhaseEnlarge
import Scalar.PhaseRescale

/-! A rational relation reduces the insertion to fewer blocks. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s r : System} {w z u y : List ℝ} {g b : List MExpr}
  {a f μ P : MExpr} {v : Vec g.length} {M : Map s w r u}

theorem Attach.combine (A : Attach M g b z y) (hr : Tower r u)
    (hP : Comb r u (value P ∘ M.pull)) (k : Fin g.length → ℤ)
    (he : ∀ p : Point w.length, value a p =
      value P p + ∑ i, (k i : ℝ) * (value (g.get i) p / (A.d : ℝ))) :
    Comb (b::r) (u++y) (value a ∘ M.pull ∘ proj u y) := by
  have h0 := hP.pull (preMap hr b y)
  rw [preMap_pull] at h0
  have ht (i : Fin g.length) := Comb.node_mul (b::r) (u++y) (top u A.hr (A.idx i)) (k i)
  apply (h0.add (Comb.sum ht)).congr
  refine Eventually.of_forall fun p => ?_
  simp only [Function.comp_apply,Pi.add_apply,he,top_node hr,A.eq,
    mul_div_cancel_left₀ _ (show (A.d:ℝ) ≠ 0 by positivity)]

theorem Level.dependent (hs : Tower s w) (hl : Level s w g μ v) (hz : z.length = g.length)
    {post : List ℝ} {x : Stream} {L : Term (w++z).length} (hL : Safe (g::s) (w++z) L)
    (hb : Bounded (w++z).get (value f - value a ∘ proj w z))
    (d : ℕ+) (k : Fin g.length → ℤ)
    (he : ∀ p : Point w.length, value a p =
      value P p + ∑ i, (k i : ℝ) * (value (g.get i) p / (d : ℝ)))
    (hrec : Output s w P (inv w μ) x (z++post)) :
    Output (g::s) (w++z) f L x post := by
  obtain ⟨r,u,hr,hx,M,hm,hP,hsep⟩ := hrec
  obtain ⟨b,ν,v',A,hlev,hd,hclock⟩ := hl.rescale hz hs hr hm d hsep
  rw [← List.append_assoc] at hx
  refine A.finish hs hr hm hl hlev hclock (hx.divide d) hL hb (A.combine hr hP k ?_)
  rw [hd]
  exact he

end Scalar.Tail.Insertion
