import Scalar.LiftSyntax
import Scalar.PhaseSpeed

/-!
# Realizing angular neighborhoods on the orbit

A joint eventual property holds somewhere on every sufficiently late
tail. This excludes a zero germ for the representative of an expression
that is eventually nonzero.
-/

namespace Scalar.Tail.Insertion

open Asymptotic Filter Numeric
open scoped Topology

variable {chk : TubeChecks} {s : System} {w : List ℝ} {a : Expr} {x y : MExpr}

theorem rational_neighborhood {P : Vec w.length → Prop} (hp : ∀ᶠ v in 𝓝 w.get, P v) :
    ∃ W : RBox, inBox w W ∧ ∀ v : Vec w.length, inBox (List.ofFn v) W → P v := by
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp hp
  choose l hl hl' using fun i => between (show w.get i - δ/2 < w.get i by linarith)
  choose r hr hr' using fun i => between (show w.get i < w.get i + δ/2 by linarith)
  let W : RBox := List.ofFn (fun i => (l i,r i))
  have h₁ (i : Fin w.length) : lower W i.val = val (l i) := by
    simp [lower,W,List.getD_eq_getElem?_getD]
  have h₂ (i : Fin w.length) : upper W i.val = val (r i) := by
    simp [upper,W,List.getD_eq_getElem?_getD]
  refine ⟨W,?_,fun v hv => hp ?_⟩
  · have hw := (box_iff (z := w.get) (Z := W)).mpr
      ⟨List.length_ofFn,fun i => by rw [h₁,h₂]; exact ⟨hl' i,hr i⟩⟩
    simpa using hw
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show δ/2 < δ by linarith)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi := (box_iff.mp hv).2 i
  rw [h₁,h₂] at hi
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hl i,hr' i]

theorem box_exists (w : List ℝ) : ∃ W, inBox w W := by
  obtain ⟨W,h,_⟩ := rational_neighborhood (w := w) (P := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  exact ⟨W,h⟩

theorem Valid.realize (h : Valid chk s w) {P : Point w.length → Prop}
    (hp : ∀ᶠ p in tube w.get, P p) :
    ∃ p : Point w.length, Orbit s p.1 (List.ofFn p.2) ∧ P p := by
  obtain ⟨A,hA,B,hB,hp⟩ := eventually_prod_iff.mp hp
  obtain ⟨W,hW,hw⟩ := rational_neighborhood hB
  obtain ⟨T,hT⟩ := eventually_atTop.mp hA
  obtain ⟨t,ht,u,hu,hu'⟩ := h.adm.visits chk h.pre hW T
  have he : u.length = w.length := (orbit_length hu).trans h.adm.length.symm
  have hex : ∃ v : Vec w.length, List.ofFn v = u := by
    generalize w.length = n at he ⊢
    subst n
    exact ⟨u.get,List.ofFn_get u⟩
  obtain ⟨v,rfl⟩ := hex
  exact ⟨(t,v),hu,hp (hT _ ht) (hw _ hu')⟩

theorem Rep.realized {n : ℕ} {p : Point n} (h : Rep s a x)
    (ho : Orbit s p.1 (List.ofFn p.2)) : value x p = a.eval p.1 := by
  rw [value,← point_env]
  exact h.agree ho

theorem Valid.nonzero (h : Valid chk s w) (hr : Rep s a x) (hx : Nice w x)
    (ha : ∀ᶠ t in atTop, a.eval t ≠ 0) : ∀ᶠ p in tube w.get, value x p ≠ 0 := by
  rcases h.sign x hx with he|he|he
  · obtain ⟨p,ho,hp,hp'⟩ := h.realize (he.and (tendsto_fst.eventually ha))
    exact (hp' ((hr.realized ho).symm.trans hp)).elim
  · exact he.mono fun _ h => h.ne'
  · exact he.mono fun _ h => h.ne

theorem Valid.positive (h : Valid chk s w) (hr : Rep s a x) (hx : Nice w x)
    (ha : Positive a) : ∀ᶠ p in tube w.get, 0 < value x p := by
  rcases h.sign x hx with he|he|he
  · obtain ⟨p,ho,hp,hp'⟩ := h.realize (he.and (tendsto_fst.eventually ha))
    exact (hp'.ne' ((hr.realized ho).symm.trans hp)).elim
  · exact he
  · obtain ⟨p,ho,hp,hp'⟩ := h.realize (he.and (tendsto_fst.eventually ha))
    exact (hp.not_ge (hp'.le.trans_eq (hr.realized ho).symm)).elim

namespace Nice

theorem add (hx : Nice w x) (hy : Nice w y) : Nice w (.add x y) := by
  refine ⟨TameExpr.of_val_den (hx.1.val.add hy.1.val) ?_,hx.2.and hy.2⟩
  intro c hc
  exact (List.mem_append.mp hc).elim (hx.1.den c) (hy.1.den c)

theorem exp (hx : Nice w x) : Nice w (.exp x) := by
  obtain ⟨n,hn⟩ := hx.1.val
  exact ⟨TameExpr.of_val_den ⟨n+1,hn.exp (Set.mem_univ _)⟩ hx.1.den,hx.2⟩

end Nice

theorem Valid.nice_node (h : Valid chk s w) (i : ℕ) : Nice w (Insertion.node s i) := by
  by_cases hi : i < w.length
  · exact h.phase ⟨i,hi⟩
  · have hl : (phases s).length ≤ i := by rw [phases_length,← h.adm.length]; omega
    simp only [Insertion.node,List.getD_eq_getElem?_getD,List.getElem?_eq_none hl,Option.getD_none]
    exact .nat _ _

theorem Valid.nice_linear (h : Valid chk s w) (l : Word) : Nice w (linear (node s) l) := by
  induction l with
  | nil => exact .nat _ _
  | cons r l ih =>
    rcases r with ⟨i,m,n⟩
    exact (((Nice.nat w m).sub (.nat w n)).mul (h.nice_node i)).add ih

theorem Valid.nice_wave (h : Valid chk s w) (l : Word) (hx : Nice w x)
    (hv : TermTame (wave s l x) w) : Nice w (wave s l x) := by
  have hn := hx.sub (h.nice_linear l)
  have he : denoms (linear angle l) = [] := by
    clear hv hn
    induction l with
    | nil => rfl
    | cons r l ih =>
      rcases r with ⟨i,m,n⟩
      simp [linear,angle,denoms,ih]
  have hd (p : MExpr.Point) : (linear angle l).Defined p := by
    clear hv hn he
    induction l with
    | nil => trivial
    | cons r l ih =>
      rcases r with ⟨i,m,n⟩
      exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,ih⟩
  refine ⟨TameExpr.of_val_den hv ?_,hn.2.mono fun p hp => ⟨hp,hd _⟩⟩
  simpa only [wave,denoms,he,List.append_nil] using hn.1.den

end Scalar.Tail.Insertion
