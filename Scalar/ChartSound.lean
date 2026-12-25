import Scalar.ChartRules

/-! # Every finite proof gives the asserted analytic germs on the indicated faces -/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face
open Filter
open scoped Topology Tubes

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b z u v : MExpr} {f g : Fn d n}
  {i : Fin n} {m : ℕ} {p q r : List MExpr}

def op₂ (k : ℕ) (f g : Fn d n) := if k = 0 then f+g else if k = 1 then f-g else f*g

def op₁ (k : ℕ) (f : Fn d n) : Fn d n :=
  if k = 0 then fun p => Real.sin (f p)
  else if k = 1 then fun p => Real.cos (f p) else fun p => Real.exp (f p)

theorem analytic₂ (k : ℕ) (hf : AnalyticAt ℝ f (c,0)) (hg : AnalyticAt ℝ g (c,0)) :
    AnalyticAt ℝ (op₂ k f g) (c,0) := by
  unfold op₂
  split_ifs
  · exact hf.add hg
  · exact hf.sub hg
  · exact hf.mul hg

theorem analytic₁ (k : ℕ) (hf : AnalyticAt ℝ f (c,0)) :
    AnalyticAt ℝ (op₁ k f) (c,0) := by
  unfold op₁
  split_ifs
  · exact Real.analyticAt_sin.comp hf
  · exact Real.analyticAt_cos.comp hf
  · exact hf.rexp

theorem Evaluates.binary (k : ℕ) (ha : Evaluates c s a f) (hb : Evaluates c s b g) :
    Evaluates c s (two k a b) (op₂ k f g) := by
  filter_upwards [ha,hb] with y hy hy' hp
  obtain ⟨hd,he⟩ := hy hp
  obtain ⟨hd',he'⟩ := hy' hp
  unfold two op₂
  split_ifs <;> simp [MExpr.Defined,MExpr.eval,hd,hd',he,he']

theorem Evaluates.unary (k : ℕ) (ha : Evaluates c s a f) :
    Evaluates c s (one k a) (op₁ k f) := by
  filter_upwards [ha] with y hy hp
  obtain ⟨hd,he⟩ := hy hp
  unfold one op₁
  split_ifs
  · exact ⟨hd,congrArg Real.sin he⟩
  · exact ⟨by simp [cosGate,MExpr.Defined,MExpr.eval,hd],
      (cosGate_eval a _).trans (congrArg Real.cos he)⟩
  · exact ⟨hd,congrArg Real.exp he⟩

theorem Evaluates.inverse (ha : Evaluates c s a f) (hf : AnalyticAt ℝ f (c,0))
    (hn : f (c,0) ≠ 0) : Evaluates c s (recip a) f⁻¹ := by
  filter_upwards [ha,hf.continuousAt.eventually_ne hn] with y hy hy' hp
  obtain ⟨hd,he⟩ := hy hp
  exact ⟨⟨trivial,hd,by rwa [he]⟩,by simp [recip,MExpr.eval,he]⟩

theorem Evaluates.coord (i : Fin n) : Evaluates c s (slot d i) (Face.coord d i) :=
  Eventually.of_forall fun _ _ => ⟨trivial,slot_eval _ _ _⟩

def Sound (x : Step) := (∀ a ∈ x.1, Correct a) → Correct x.2

theorem leaf_sound (p : Head × MExpr) : Sound (leaf p) := by
  obtain ⟨⟨d,n,s⟩,a⟩ := p
  simp only [Sound,leaf,item]
  intro _ c hc
  have ha : a.Defined (aenv c) := hc a (by simp)
  exact ⟨fun y => a.eval (aenv y.1),(coeff_analytic ha).comp_of_eq analyticAt_fst rfl,coeff_eval [] ha,coeff_eval s ha⟩

theorem input_sound (p : Head × ℕ) (hi : p.2 < p.1.2.1) : Sound (input p) := by
  obtain ⟨⟨d,n,s⟩,i⟩ := p
  simp only [Sound,input,item]
  intro _ c _
  exact ⟨_,analytic_coord ⟨i,hi⟩,Evaluates.coord ⟨i,hi⟩,Evaluates.coord ⟨i,hi⟩⟩

theorem binary_sound (x : (Head × ℕ) × Body × Body) : Sound (binary x) := by
  obtain ⟨⟨⟨d,n,s⟩,k⟩,⟨a,b,p⟩,⟨u,v,q⟩⟩ := x
  simp only [Sound,binary,item,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  rintro ⟨h₁,h₂⟩ c hc
  obtain ⟨hp,hq⟩ := guards_append.mp hc
  obtain ⟨f,hf,ha,hb⟩ := h₁ c hp
  obtain ⟨g,hg,hu,hv⟩ := h₂ c hq
  exact ⟨_,analytic₂ k hf hg,ha.binary k hu,hb.binary k hv⟩

theorem unary_sound (x : (Head × ℕ) × Body) : Sound (unary x) := by
  obtain ⟨⟨⟨d,n,s⟩,k⟩,a,b,p⟩ := x
  simp only [Sound,unary,item,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  intro h c hc
  obtain ⟨f,hf,ha,hb⟩ := h c hc
  exact ⟨_,analytic₁ k hf,ha.unary k,hb.unary k⟩

theorem inverse_sound (x : (Head × Body) × Split) : Sound (inverse x) := by
  obtain ⟨⟨⟨d,n,s⟩,⟨a,b,p⟩⟩,z,q⟩ := x
  simp only [Sound,inverse,item,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  rintro ⟨h₁,h₂⟩ c hc
  obtain ⟨hn,hpq⟩ := guards_cons.mp hc
  obtain ⟨hp,hq⟩ := guards_append.mp hpq
  obtain ⟨f,hf,ha,hb⟩ := h₁ c hp
  have hh := (Correct.get h₂ hq hf ha).center
  have hne : f (c,0) ≠ 0 := by rw [hh.2]; exact hn.2.2
  exact ⟨_,hf.inv hne,ha.inverse hf hne,hb.inverse hf hne⟩

theorem compose_sound (x : (Head × Rows) × Body × Split) : Sound (compose x) := by
  obtain ⟨⟨⟨d,n,s⟩,w⟩,⟨a,b,p⟩,z,q⟩ := x
  simp only [Sound,compose,item,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  rintro ⟨h₁,h₂⟩ c hc
  obtain ⟨hp,hq⟩ := guards_append.mp hc
  obtain ⟨f,hf,ha,hb⟩ := h₁ c hp
  have hz := Correct.get h₂ hq hf ha
  exact ⟨_,hf.comp_of_eq (transform_analytic _ _) (by simp [transform]),pull_eval w hb,pull_eval w hz⟩

theorem removal_sound (T : Identities) (x : Removal) (h : checked T x) : Sound (remove x) := by
  obtain ⟨⟨⟨d,n,s⟩,i,m⟩,⟨⟨a,b,p⟩,z,q⟩,u,v,r⟩ := x
  obtain ⟨hi,hm,hz,he⟩ := h
  simp only [Sound,remove,item,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact fun hh => remove_sound (i := ⟨i,hi⟩) T hm hz he hh.1 hh.2.1 hh.2.2

theorem Valid.correct {T : Identities} {r : Row} (h : Valid T r) : Correct r := by
  apply Derivation.sound h
  intro l x hx
  change Sound (l,x)
  rcases hx with ⟨p,hp,he⟩ | ⟨p,hp,he⟩ | ⟨p,hp,he⟩ | ⟨p,hp,he⟩ |
    ⟨p,hp,he⟩ | ⟨p,hp,he⟩ | ⟨p,hp,he⟩ <;> rw [← he]
  · exact leaf_sound p
  · exact input_sound p hp
  · exact binary_sound p
  · exact unary_sound p
  · exact inverse_sound p
  · exact compose_sound p
  · exact removal_sound T p hp

end Scalar.Tail.Asymptotic.Face
