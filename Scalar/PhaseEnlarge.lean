import Scalar.PhaseRelation
import Scalar.PhaseOutput

/-! A new independent limiting speed joins the last block. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame
variable {s r : System} {w z u y : List ℝ} {g b : List MExpr}
  {a f μ ν : MExpr} {v : Vec g.length} {α : ℝ}

@[simp] theorem on_old (g : List MExpr) (a : MExpr) (i : Fin g.length) :
    (g++[a]).get (old g a i) = g.get i := by simp [old,List.getElem_append_left]

@[simp] theorem on_last (g : List MExpr) (a : MExpr) :
    (g++[a]).get (last g a) = a := by simp [last]

theorem old_or_last (g : List MExpr) (a : MExpr) {P : Fin (g++[a]).length → Prop}
    (h : ∀ i, P (old g a i)) (hh : P (last g a)) : ∀ i, P i := by
  intro i
  by_cases hi : i.val < g.length
  · exact h ⟨i.val,hi⟩
  have he : i = last g a := by
    apply Fin.ext
    have h := i.isLt
    simp only [last,List.length_append,List.length_cons,List.length_nil] at *
    omega
  exact he ▸ hh

theorem Level.enlarge (hl : Level s w g μ v) (ha : Nice w a)
    (hlim : Tendsto (fun p => value (rate s a) p / value μ p) (tube w.get) (𝓝 α))
    {v' : Vec (g++[a]).length} (h1 : Nonresonant v') (h2 : v' (last g a) = α)
    (h3 : ∀ i, v' (old g a i) = v i) : Level s w (g++[a]) μ v' := by
  refine ⟨?_,hl.regular,hl.pos,?_,hl.safe,?_,h1⟩
  · refine old_or_last g a ?_ ?_
    · intro i; rw [on_old]; exact hl.nice i
    · rw [on_last]; exact ha
  · obtain ⟨i,hi⟩ := hl.choose
    exact ⟨old g a i,by rw [on_old]; exact hi⟩
  · refine old_or_last g a ?_ ?_
    · intro i; rw [h3,on_old]; exact hl.lim i
    · rw [h2,on_last]; exact hlim

def attach_one (s : System) (w : List ℝ) (hz : z.length = g.length) (a : MExpr) (t : ℝ) :
    Attach (Map.refl s w) g (g++[a]) z (z++[t]) where
  hl := hz
  hr := by simp [hz]
  idx := old g a
  d := 1
  center := by
    intro i
    have hi : i.val < z.length := by rw [hz]; exact i.isLt
    simp [old,List.getElem_append_left hi]
  eq := by intro i p; simp [Map.pull,Map.refl,old,List.getElem_append_left]
  der := by intro i; simp [Map.pull,Map.refl,old,List.getElem_append_left]

theorem Attach.finish {M : Map s w r u} (A : Attach M g b z y)
    (hs : Tower s w) (hr : Tower r u) (hm : Compatible M)
    (hl : Level s w g μ v) {v' : Vec b.length} (hlev : Level r u b ν v')
    (hclock : ∀ p, value ν p = value μ (M.pull p) / (A.d:ℝ))
    {post : List ℝ} {x : Stream} (hx : Rich x ((u++y)++post))
    {L : Term (w++z).length} (hL : Safe (g::s) (w++z) L)
    (hb : Bounded (w++z).get (value f - value a ∘ proj w z))
    (hc : Comb (b::r) (u++y) (value a ∘ M.pull ∘ proj u y)) :
    Output (g::s) (w++z) f L x post := by
  refine ⟨_,_,.step hr hlev A.hr,hx,A.map hs hr,A.compat hs hr hm,?_,A.safe hs hr hl hlev hclock hL⟩
  apply hc.combine
  refine bounded_congr (bounded_comp hb (A.map hs hr).tends) ?_
  exact Eventually.of_forall fun p => by simp only [Function.comp_apply,Pi.sub_apply,A.projection]

theorem Level.independent (hs : Tower s w) (hl : Level s w g μ v) (hz : z.length = g.length)
    {post : List ℝ} {x : Stream} (hx : Rich x ((w++z)++post))
    {L : Term (w++z).length} (hL : Safe (g::s) (w++z) L)
    (hb : Bounded (w++z).get (value f - value a ∘ proj w z))
    {v' : Vec (g++[a]).length} (hlev : Level s w (g++[a]) μ v') :
    Output (g::s) (w++z) f L x post := by
  obtain ⟨t,ht⟩ := hx.fresh
  let A := attach_one s w hz a t
  refine A.finish hs hs (Compatible.refl s w) hl hlev ?_ ?_ hL hb ?_
  · intro p; simp [A,attach_one,Map.pull,Map.refl]
  · simpa [List.append_assoc] using ht
  · have hc := Comb.top hs A.hr (last g a)
    rw [on_last] at hc
    apply hc.congr
    exact Eventually.of_forall fun p => by simp [Map.pull,Map.refl]

end Scalar.Tail.Insertion
