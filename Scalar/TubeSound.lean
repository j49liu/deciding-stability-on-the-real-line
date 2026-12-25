import Scalar.TubeRule

/-! # Soundness of tube proofs at each point of the closed box -/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Numeric Asymptotic
open scoped Topology

variable {d : ℕ} {c : Ang d} {a b : MExpr} {k : ℕ} {l : List Goal} {W : RBox}
  {I : Identities} {C : ChartTests}

theorem BasicRule.sound (hw : W.length = d) (hl : ∀ g ∈ l, Holds c g)
    (h : BasicRule I W l k a) : Holds c (k,a) := by
  rcases h with ⟨rfl,ha⟩|⟨rfl,ha,hz⟩|⟨n,hn,ha⟩|⟨rfl,n,b,hn,hb,rfl⟩
  · refine ⟨domain_iff.mpr fun b hb => ?_,by constructor <;> simp⟩
    have hh := hl _ (ha _ hb)
    exact ⟨hh.1,hh.2.nz rfl⟩
  · have hd := (hl _ ha).1
    rw [hw] at hz
    refine ⟨hd,?_⟩
    have he : value a =ᶠ[tube c] 0 := (I.spec hd).mp hz
    exact ⟨by simp,by simp,fun _ => tendsto_const_nhds.congr' he.symm,by simp⟩
  · have hh := hl _ ha
    refine ⟨(rescale_domain hn).mp hh.1,Need.descend hn ?_⟩
    rw [← rescale_value]
    exact hh.2
  · exact ⟨(rescale_domain hn).mpr (hl _ hb).1,by constructor <;> simp⟩

theorem ScaleRule.sound (hl : ∀ g ∈ l, Holds c g)
    (h : ScaleRule l k a) : Holds c (k,a) := by
  obtain ⟨m,n,b,rfl,hb,h⟩ := h
  refine ⟨monomial_domain _ _ (hl _ hb).1,Need.congr ?_ (monomial_value _ _ _).symm⟩
  rcases h with rfl|⟨rfl,h⟩|⟨rfl,h⟩
  · exact ⟨by simp,fun _ => scale_pos ..,by simp,by simp⟩
  · refine ⟨by simp,by simp,fun _ => scale_small ?_,by simp⟩
    rcases h with ⟨rfl,h⟩|h
    · exact Or.inl ⟨by ext; simp [value,MExpr.eval],sub_neg.mpr (by exact_mod_cast h)⟩
    · rw [← value_neg]
      exact Or.inr ((hl _ h).2.large rfl)
  · refine ⟨by simp,by simp,by simp,fun _ => scale_large ?_⟩
    rcases h with ⟨rfl,h⟩|h
    · exact Or.inl ⟨by ext; simp [value,MExpr.eval],sub_pos.mpr (by exact_mod_cast h)⟩
    · exact Or.inr ((hl _ h).2.large rfl)

theorem Corners.sound {n : ℕ} {gs : List MExpr} (hw : W.length = d) (hc : c ∈ closedBox d W)
    (h : Corners W k n b gs) : Permits k (b.eval (aenv c)) ∧ ∀ g ∈ gs, g.Defined (aenv c) := by
  have hx := axial_contains hw hc
  exact ⟨h.1.sound (enclosure_sound b hx h.1.valid).2,
    fun g hg => (enclosure_sound g hx (h.2 g hg)).1⟩

theorem Prior.args {s : List MExpr} {u : MExpr} (hl : ∀ g ∈ l, Holds c g)
    (h : Prior l k u s) : SmallArgs c s :=
  ⟨fun a ha => (hl (_,a) (h.2.2.2 _ ha).1).1,fun a ha => (hl (_,a) (h.2.2.2 _ ha).1).2.pos rfl,
    fun a ha => (hl (_,a) (h.2.2.2 _ ha).2).2.small rfl⟩

theorem ChartRule.sound (hw : W.length = d) (hc : c ∈ closedBox d W)
    (hl : ∀ g ∈ l, Holds c g) (h : ChartRule I C W l k a) : Holds c (k,a) := by
  obtain ⟨u,s,v,b,gs,n,ha,hu,ht,hc',hi⟩ := h
  rw [hw] at ht hi
  obtain ⟨hs,hg⟩ := hc'.sound hw hc
  obtain ⟨hd,htend⟩ := chart_limit C (hu.args hl) ht hg
  have hda : Domain c a := (hl _ ha).1
  have hdu : Domain c u := (hl _ hu.1).1
  have hpos : ∀ᶠ p in tube c, 0 < value u p := (hl _ hu.1).2.pos rfl
  have he : value a =ᶠ[tube c] value u * value (plug d s v) :=
    (I.eq hda (b := .mul _ _) (hdu.and hd)).mp hi
  refine ⟨hda,⟨?_,?_,?_,?_⟩⟩
  · intro _
    filter_upwards [hpos,he,htend.eventually_ne hs.nz] with p hp he' hn
    rw [he',Pi.mul_apply]
    exact mul_ne_zero hp.ne' hn
  · intro hk
    filter_upwards [hpos,he,htend.eventually_const_lt (hs.pos (Or.inl hk))] with p hp he' hv
    rw [he',Pi.mul_apply]
    exact mul_pos hp hv
  · intro hk
    have hs' : Tendsto (value u) (tube c) (𝓝 0) :=
      (hl _ (hu.2.1.resolve_left (not_not.mpr hk))).2.small rfl
    simpa only [zero_mul] using (hs'.mul htend).congr' he.symm
  · intro hk
    have hl' : Grows c (value u) := (hl _ (hu.2.2.1.resolve_left (not_not.mpr hk))).2.large rfl
    exact hl'.mul_limit (hs.pos (Or.inr hk)) htend he

theorem sound (hw : W.length = d) (hc : c ∈ closedBox d W)
    {g : Goal} (h : Provable (rule I C) W g) : Holds c g := by
  refine h.sound (P := Holds c) fun l ⟨k,a⟩ hl hr => ?_
  rcases hr with h|h|h
  · exact BasicRule.sound hw hl h
  · exact ScaleRule.sound hl h
  · exact ChartRule.sound hw hc hl h

end Scalar.Tail.Tubes
