import Scalar.PhaseFreeze

/-! Reduction to a formula on the preceding blocks when the normalized rate is bounded. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s : System} {w z : List ℝ} {g : List MExpr} {a μ : MExpr}
  {v : Vec g.length} {chk : TubeChecks}

theorem bounded_congr {d : ℕ} {c : Ang d} {A B : Term d} (ha : Bounded c A)
    (he : A =ᶠ[tube c] B) : Bounded c B := by
  obtain ⟨m,h⟩ := ha
  exact ⟨m, (h.and he).mono fun p hp => by rw [← hp.2]; exact hp.1⟩

theorem bounded_comp {d e : ℕ} {c : Ang d} {b : Ang e} {A : Term d}
    {f : Point e → Point d} (ha : Bounded c A) (hf : Tendsto f (tube b) (tube c)) :
    Bounded b (A ∘ f) := by
  obtain ⟨m,h⟩ := ha; exact ⟨m,hf.eventually h⟩

theorem fast_sub {d n : ℕ} {c : Ang d} {A B : Term d} {D : Point d → Point d}
    {e : Ang n →L[ℝ] Ang d} {v : Ang n} {j k : ℕ}
    (hd : Fast c D e v) (hc : Good c) (ha : Tame c j A) (hb : Tame c k B)
    (h : Bounded c (A-B)) (h1 : Bounded c (Asymptotic.along D A)) :
    Bounded c (Asymptotic.along D B) := by
  have ht := (ha.mono Set.Subset.rfl (le_max_left j k)).sub
    (hb.mono Set.Subset.rfl (le_max_right _ _))
  have h2 := hd.bounded hc.trichotomy ht h
  refine bounded_congr ((boundedSpace c).sub_mem h1 h2) ?_
  filter_upwards [ha.path D,hb.path D,ht.path D] with p h1 h2 h3
  have he := HasDerivAt.unique h3 (HasDerivAt.sub h1 h2)
  simp [he]

theorem Level.reduce (hl : Level s w g μ v) (hz : z.length = g.length)
    (hs : Tower s w) (ht : Valid chk (g::s) (w++z)) (hw : Valid chk s w)
    (hc : Good (w++z).get) (hc' : Good w.get) (ha : Nice (w++z) a)
    (hb : Bounded (w++z).get (value (.div (rate (g::s) a) (large w z μ)))) :
    ∃ b α, Nice w b ∧ Bounded (w++z).get (value a - value b ∘ proj w z) ∧
      Tendsto (fun p => value (rate s b) p / value μ p) (tube w.get) (𝓝 α) := by
  have hf := hl.fast hz hs ht
  obtain ⟨k,hk⟩ := ha.1.val
  have hd := bounded_congr hb (normalized_along ht ha μ).symm
  have hm := hf.variation hc.trichotomy hc.factors (spans w hz) hk hd
  obtain ⟨b,hn,hr⟩ := freeze_bounded ha hk hm
  let M := preMap hs g z
  have hv : value (M.on b) = value b ∘ proj w z := by
    funext p; rw [M.value]; simp [M]
  obtain ⟨j,hj⟩ := (M.nice hn).1.val
  change Tame (w++z).get j (value (M.on b)) at hj
  rw [hv] at hj
  have hh := fast_sub hf hc hk hj hr hd
  rw [← hv] at hh
  have ha' := bounded_congr hh (normalized_along ht (M.nice hn) μ)
  have he := (preMap_compat hs g z).rate hs (.step hs hl hz) hn
  have hb' : Bounded (w++z).get (value (.div (rate s b) μ) ∘ proj w z) := by
    apply bounded_congr ha'
    filter_upwards [he] with p hp
    change value (rate (g::s) (M.on b)) p / value (large w z μ) p =
      value (rate s b) (proj w z p) / value μ (proj w z p)
    rw [lifted]
    exact congrArg (· / value μ (proj w z p)) (by simpa only [preMap_pull,Function.comp_def,M] using! hp)
  have hb'' : Bounded w.get (value (.div (rate s b) μ)) := by
    apply bounded_congr (bounded_comp hb' (pinned w hz))
    exact Eventually.of_forall fun p => by simp
  obtain ⟨m,hM⟩ := ((hw.rate hn).div hl.regular (hl.pos.mono fun _ h => h.ne')).1.val
  obtain ⟨u,_,_,hlim⟩ := hc'.trichotomy.bounded hM hb''
  exact ⟨b,u w.get,hn,hr,hlim.center⟩

end Scalar.Tail.Insertion
