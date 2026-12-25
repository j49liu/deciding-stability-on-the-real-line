import Scalar.TubeSound

/-!
# Composing proofs along a shrinking sequence

One certificate is available on every sufficiently small box. This
form of completeness permits finite intersections of requirements.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

variable {d : ℕ} {c : Ang d} {a b : MExpr} {k m n : ℕ}

structure Context (c : Ang d) where
  I : Identities
  C : ChartTests
  W : ℕ → RBox
  shrinks : Shrinks c W

namespace Context
variable {X : Context c}

def Verified (X : Context c) (k : ℕ) (a : MExpr) :=
  ∀ᶠ r in atTop, Provable (rule X.I X.C) (X.W r) (k,a)

theorem Verified.holds (h : X.Verified k a) : Holds c (k,a) := by
  obtain ⟨r,hr⟩ := h.exists
  have he := (box_iff.mp (X.shrinks.inside r)).2
  exact sound (X.shrinks.len r)
    ⟨fun i => (he i).1.le,fun i => (he i).2.le⟩ hr

theorem Verified.retime (h : X.Verified 0 a) (hm : 0 < m) : X.Verified 0 (rescale m a) := by
  filter_upwards [h] with r hr
  exact derive (s := [(0,a)]) (by simpa using hr)
    (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl,m,a,hm,List.mem_cons_self,rfl⟩))))

theorem Verified.descend (hm : 0 < m) (h : X.Verified k (rescale m a)) : X.Verified k a := by
  filter_upwards [h] with r hr
  exact derive (s := [(k,rescale m a)]) (by simpa using hr)
    (Or.inl (Or.inr (Or.inr (Or.inl ⟨m,hm,List.mem_cons_self⟩))))

theorem Verified.zero (h : X.Verified 0 a) (he : ∀ᶠ p in tube c, value a p = 0) :
    X.Verified 3 a := by
  have hi := (X.I.spec h.holds.1).mpr he
  filter_upwards [h] with r hr
  refine derive (s := [(0,a)]) (by simpa using hr) (Or.inl (Or.inr (Or.inl
    ⟨rfl,List.mem_cons_self,?_⟩)))
  rw [X.shrinks.len]
  exact hi

theorem verify_domain (h : ∀ b ∈ denoms a, X.Verified 1 b) : X.Verified 0 a := by
  filter_upwards [all_list (s := denoms a)
    (P := fun b n => Provable (rule X.I X.C) (X.W n) (1,b)) h] with r hr
  refine derive (s := (denoms a).map (1,·)) ?_ (Or.inl (Or.inl ⟨rfl,?_⟩))
  · simpa using hr
  · exact fun b hb => List.mem_map.mpr ⟨b,hb,rfl⟩

theorem verify_nat (X : Context c) (m : ℕ) : X.Verified 0 (.nat m) :=
  verify_domain (by simp [denoms])

private theorem denominator {a b : MExpr} (hb : b ∈ denoms a) :
    (denoms b).length < (denoms a).length ∧ denoms b ⊆ denoms a := by
  induction a with
  | nat | var => simp [denoms] at hb
  | sin _ ih | exp _ ih => exact ih hb
  | add x y ix iy | sub x y ix iy | mul x y ix iy =>
    simp only [denoms,List.mem_append,List.length_append] at hb ⊢
    rcases hb with h|h
    · exact ⟨by have := (ix h).1; omega,fun _ ha => List.mem_append_left _ ((ix h).2 ha)⟩
    · exact ⟨by have := (iy h).1; omega,fun _ ha => List.mem_append_right _ ((iy h).2 ha)⟩
  | div x y ix iy =>
    simp only [denoms,List.mem_cons,List.mem_append,List.length_append,List.length_cons] at hb ⊢
    rcases hb with rfl|h|h
    · exact ⟨by omega,fun _ ha => List.mem_cons_of_mem _ (List.mem_append_right _ ha)⟩
    · exact ⟨by have := (ix h).1; omega,
        fun _ ha => List.mem_cons_of_mem _ (List.mem_append_left _ ((ix h).2 ha))⟩
    · exact ⟨by have := (iy h).1; omega,
        fun _ ha => List.mem_cons_of_mem _ (List.mem_append_right _ ((iy h).2 ha))⟩

theorem domain_by_denominators {a : MExpr} (ha : Domain c a)
    (h : ∀ b ∈ denoms a, Domain c b → X.Verified 0 b →
      (∀ᶠ p in tube c, value b p ≠ 0) → X.Verified 1 b) : X.Verified 0 a := by
  apply verify_domain
  intro b hb
  obtain ⟨hd,hn⟩ := domain_iff.mp ha b hb
  exact h b hb hd (domain_by_denominators hd fun y hy => h y ((denominator hb).2 hy)) hn
termination_by (denoms a).length
decreasing_by exact (denominator hb).1

theorem Verified.monoPos (h : X.Verified 0 a) (m n : ℕ) :
    X.Verified 2 (monomial m n a) := by
  filter_upwards [h] with r hr
  exact derive (s := [(0,a)]) (by simpa using hr)
    (Or.inr (Or.inl ⟨m,n,a,rfl,List.mem_cons_self,Or.inl rfl⟩))

theorem Verified.monoSmall (h : X.Verified 0 a)
    (hs : a = .nat 0 ∧ m < n ∨ X.Verified 4 (neg a)) : X.Verified 3 (monomial m n a) := by
  rcases hs with h'|h'
  · filter_upwards [h] with r hr
    exact derive (s := [(0,a)]) (by simpa using hr)
      (Or.inr (Or.inl ⟨m,n,a,rfl,List.mem_cons_self,Or.inr (Or.inl ⟨rfl,Or.inl h'⟩)⟩))
  · filter_upwards [h,h'] with r hr hr'
    exact derive (s := [(0,a),(4,neg a)]) (by simp [hr,hr'])
      (Or.inr (Or.inl ⟨m,n,a,rfl,List.mem_cons_self,Or.inr (Or.inl ⟨rfl,Or.inr (by simp)⟩)⟩))

theorem Verified.monoLarge (h : X.Verified 0 a)
    (hs : a = .nat 0 ∧ n < m ∨ X.Verified 4 a) : X.Verified 4 (monomial m n a) := by
  rcases hs with h'|h'
  · filter_upwards [h] with r hr
    exact derive (s := [(0,a)]) (by simpa using hr)
      (Or.inr (Or.inl ⟨m,n,a,rfl,List.mem_cons_self,Or.inr (Or.inr ⟨rfl,Or.inl h'⟩)⟩))
  · filter_upwards [h,h'] with r hr hr'
    exact derive (s := [(0,a),(4,a)]) (by simp [hr,hr'])
      (Or.inr (Or.inl ⟨m,n,a,rfl,List.mem_cons_self,Or.inr (Or.inr ⟨rfl,Or.inr (by simp)⟩)⟩))

theorem corners (X : Context c) {gs : List MExpr} (hb : b.Defined (aenv c))
    (hp : Permits k (b.eval (aenv c))) (hg : ∀ g ∈ gs, g.Defined (aenv c)) :
    ∀ᶠ r in atTop, Corners (X.W r) k r b gs := by
  have he (g : MExpr) (h : g.Defined (aenv c)) :=
    enclosure_converges X.shrinks.converges tendsto_id h
  exact (hp.complete (he _ hb)).and (all_list
    (P := fun (g : MExpr) r => (enclose g.code (axial (X.W r)) r).Valid)
    fun g h => (he _ (hg _ h)).good)

structure Ready (X : Context c) (k : ℕ) (u : MExpr) (s : List MExpr) : Prop where
  pos : X.Verified 2 u
  small : k = 3 → X.Verified 3 u
  large : k = 4 → X.Verified 4 u
  args : ∀ a ∈ s, X.Verified 2 a ∧ X.Verified 3 a

variable {u v : MExpr} {s gs : List MExpr}

theorem Ready.smallArgs (h : X.Ready k u s) : SmallArgs c s :=
  ⟨fun a ha => (h.args a ha).1.holds.1,fun a ha => (h.args a ha).1.holds.2.pos rfl,
    fun a ha => (h.args a ha).2.holds.2.small rfl⟩

theorem Ready.prior (h : X.Ready k u s) :
    ∀ᶠ r in atTop, ∃ l : List Goal, (∀ g ∈ l, Provable (rule X.I X.C) (X.W r) g) ∧ Prior l k u s := by
  let V (r : ℕ) := Provable (rule X.I X.C) (X.W r)
  have hs : ∀ᶠ r in atTop, k = 3 → V r (3,u) := by
    by_cases hk : k = 3
    · exact (h.small hk).mono fun _ h _ => h
    · exact .of_forall fun _ he => (hk he).elim
  have hl : ∀ᶠ r in atTop, k = 4 → V r (4,u) := by
    by_cases hk : k = 4
    · exact (h.large hk).mono fun _ h _ => h
    · exact .of_forall fun _ he => (hk he).elim
  have ha : ∀ᶠ r in atTop, ∀ a ∈ s, V r (2,a) ∧ V r (3,a) :=
    all_list (P := fun a r => V r (2,a) ∧ V r (3,a)) fun a ha =>
      (h.args a ha).1.and (h.args a ha).2
  filter_upwards [h.pos,hs,hl,ha] with r hp hs' hl' ha'
  let l : List Goal := [(2,u)] ++ (if k = 3 then [(3,u)] else []) ++
    (if k = 4 then [(4,u)] else []) ++ s.map (2,·) ++ s.map (3,·)
  refine ⟨l,?_,by simp [l,Prior]; grind⟩
  change ∀ g ∈ l, V r g
  simp only [l,List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton]
  split_ifs <;> simp [show V r (2,u) from hp] <;> grind

theorem verify_chart (h : X.Ready k u s) (ha : X.Verified 0 a)
    (ht : X.C.chartTest (d,s.length,v.code,b.code,gs.map MExpr.code))
    (hg : ∀ g ∈ gs, g.Defined (aenv c)) (hp : Permits k (b.eval (aenv c)))
    (he : value a =ᶠ[tube c] value u * value (plug d s v)) :
    X.Verified k a := by
  have hb := (X.C.sound ht hg).1
  have hd := (chart_limit X.C h.smallArgs ht hg).1
  have hi := (X.I.eq ha.holds.1 (b := .mul u (plug d s v)) (h.pos.holds.1.and hd)).mpr he
  filter_upwards [h.prior,ha,X.corners hb hp hg] with r hpr ha' hco
  obtain ⟨l,hl,hr⟩ := hpr
  refine derive (s := (0,a) :: l) (List.forall_mem_cons.mpr ⟨ha',hl⟩) (Or.inr (Or.inr ?_))
  unfold ChartRule
  rw [X.shrinks.len]
  refine ⟨u,s,v,b,gs,r,List.mem_cons_self,?_,ht,hco,hi⟩
  simp only [Prior,List.mem_cons] at hr ⊢
  grind

end Context
end Scalar.Tail.Tubes
