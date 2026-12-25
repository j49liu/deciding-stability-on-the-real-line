import Scalar.Results

/-!
# Universal one-parameter families for the stability tests

One enumerable relation suffices for all reductions. A parameter encodes a
program and an input. Its section is the set of integers accepted on that
input. Keeping this relation fixed also fixes the sine expression before
the source predicate of any reduction is chosen.
-/

namespace Scalar.FixedFamilies

open Encodable Machine Nat.Partrec.Code

/-- Completeness on all natural parameters, without a promise on their codes. -/
def Complete (C : (ℕ → Prop) → Prop) (p : ℕ → Prop) : Prop :=
  C p ∧ ∀ q, C q → q ≤₀ p

theorem Complete.congr {C p q} (h : Complete C p) (he : ∀ i, p i ↔ q i) : Complete C q :=
  (funext fun i => propext (he i) : p = q) ▸ h

/-- A section contains exactly the labels accepted by the program on the paired data. -/
def U (e n : ℕ) : Prop := Predicate (encodeInstance (program e) (encode (data e,n)))

theorem enumerable : Enumerable U := by
  have h : Primrec (fun a : ℕ × ℕ =>
      encodeInstance (program a.1) (encode (data a.1,a.2))) :=
    encodeInstance_primrec₂.comp (program_primrec.comp .fst)
      (Primrec.encode.comp ((data_primrec.comp .fst).pair .snd))
  exact Partrec.comp predicate_re h.to_comp

/-- The change of parameter embeds every section unchanged. -/
theorem universal {R : ℕ → ℕ → Prop} (h : Enumerable R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e n, R e n ↔ U (f e) n := by
  unfold Enumerable REPred Partrec at h
  obtain ⟨c,hc⟩ := exists_code.mp h
  refine ⟨encodeInstance c,encodeInstance_primrec₂.comp (.const c) .id,?_⟩
  intro e n
  simp only [U,program_encodeInstance,data_encodeInstance]
  change R e n ↔ (partialEval (encodeInstance c (encode (e,n)))).Dom
  rw [show partialEval (encodeInstance c (encode (e,n))) =
      Part.bind (decode (α := ℕ × ℕ) (encode (e,n)))
        (fun a : ℕ × ℕ => (Part.assert (R a.1 a.2) fun _ => Part.some ()).map encode) by
    simp only [partialEval,program_encodeInstance,data_encodeInstance]
    rw [hc]]
  simp only [Encodable.encodek,Part.coe_some,Part.bind_some]
  change R e n ↔ ∃ _ : R e n, True
  simp

def FiniteSection (e : ℕ) := Set.Finite {n | U e n}
def EmptySection (e : ℕ) := ∀ n, ¬ U e n

private theorem re_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Primrec f) :
    REPred (fun x => p (f x)) := Partrec.comp hp hf.to_comp

theorem finite_upper : SigmaTwo FiniteSection := by
  let R (a : ℕ × ℕ) (k : ℕ) := U a.1 (a.2+1+k)
  have h : REPred (fun a : (ℕ × ℕ) × ℕ => R a.1 a.2) := by
    have hpr : Primrec (fun a : (ℕ × ℕ) × ℕ => (a.1.1,a.1.2+1+a.2)) :=
      (Primrec.fst.comp .fst).pair
        (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp .fst)) .snd)
    have hr : REPred (fun a : ℕ × ℕ => U a.1 a.2) := enumerable
    have hh := re_comp hr hpr
    exact hh
  refine ⟨fun e m => ∃ k, R (e,m) k, project_enumerable (P := R) h, ?_⟩
  intro e
  constructor
  · intro hf
    obtain ⟨m,hm⟩ := Set.Finite.bddAbove hf
    refine ⟨m,?_⟩
    rintro ⟨k,hk⟩
    have : m+1+k ≤ m := hm hk
    omega
  · rintro ⟨m,h⟩
    apply (Set.finite_Iic m).subset
    intro n hn
    by_contra he
    have hmn : m+1 ≤ n := Nat.lt_of_not_ge he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact h ⟨k,hn⟩

theorem finite_complete : Complete SigmaTwo FiniteSection := by
  refine ⟨finite_upper,?_⟩
  intro p hp
  obtain ⟨R,hR,h⟩ := finite_sections hp
  obtain ⟨f,hf,he⟩ := universal hR
  refine ⟨f,hf.to_comp,fun e => ?_⟩
  have eq : R e = U (f e) := funext fun n => propext (he e n)
  simpa only [eq,FiniteSection] using h e

theorem infinite_complete : Complete PiTwo (fun e => ¬ FiniteSection e) := by
  refine ⟨?_,?_⟩
  · simpa [PiTwo] using finite_upper
  · intro p hp
    obtain ⟨f,hf,he⟩ := finite_complete.2 (fun e => ¬ p e) hp
    exact ⟨f,hf,fun e => by simpa using not_congr (he e)⟩

theorem empty_complete : Complete PiOne EmptySection := by
  refine ⟨?_,?_⟩
  · apply (project_enumerable (P := U) enumerable).of_eq
    simp [EmptySection]
  · intro p hp
    obtain ⟨R,hR,h⟩ := empty_sections hp
    obtain ⟨f,hf,he⟩ := universal hR
    refine ⟨f,hf.to_comp,fun e => ?_⟩
    simpa only [he,EmptySection] using h e

/-- The only parameter leaf is replaced by the natural number e. -/
inductive Template where
  | nat (k : ℕ)
  | param
  | var
  | add (a b : Template)
  | sub (a b : Template)
  | mul (a b : Template)
  | sin (a : Template)

namespace Template

/-- Substitute e at all parameter leaves and u at all variable leaves. -/
def term : Template → ℕ → Expr → Expr
  | .nat k, _, _ => .nat k
  | .param, e, _ => .nat e
  | .var, _, u => u
  | .add a b, e, u => .add (a.term e u) (b.term e u)
  | .sub a b, e, u => .sub (a.term e u) (b.term e u)
  | .mul a b, e, u => .mul (a.term e u) (b.term e u)
  | .sin a, e, u => .sin (a.term e u)

theorem term_pr (a : Template) (u : Expr) : Primrec (fun e => (a.term e u).code) := by
  induction a with
  | nat k => exact Primrec.const (Expr.nat k).code
  | param => exact Primrec₂.natPair.comp (.const 0) .id
  | var => exact Primrec.const u.code
  | add _ _ ha hb => exact Primrec₂.natPair.comp (.const 2) (Primrec₂.natPair.comp ha hb)
  | sub _ _ ha hb => exact Primrec₂.natPair.comp (.const 3) (Primrec₂.natPair.comp ha hb)
  | mul _ _ ha hb => exact Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp ha hb)
  | sin _ ha => exact Primrec₂.natPair.comp (.const 6) ha

def Represents (a : Template) (Q : ℕ → ℝ → ℝ) :=
  ∀ e (u : Expr) x, u.Defined x →
    (a.term e u).Defined x ∧ (a.term e u).eval x = Q e (u.eval x)

theorem of_ring {Q : ℕ → (Unit → ℝ) → ℝ} (h : SineRing Q) :
    ∃ a : Template, Represents a (fun e x => Q e (fun _ => x)) := by
  induction h with
  | const k =>
    cases k with
    | ofNat n => exact ⟨.nat n,by simp [Represents,term,Expr.Defined,Expr.eval]⟩
    | negSucc n =>
      exact ⟨.sub (.nat 0) (.nat (n+1)),by simp [Represents,term,Expr.Defined,Expr.eval]⟩
  | param => exact ⟨.param,fun _ _ _ _ => ⟨trivial,rfl⟩⟩
  | coord i => exact ⟨.var,fun _ _ _ hx => ⟨hx,rfl⟩⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    refine ⟨.add a b,fun e u x hx => ?_⟩
    obtain ⟨da,ea⟩ := ha e u x hx
    obtain ⟨db,eb⟩ := hb e u x hx
    simp [term,Expr.Defined,Expr.eval,da,ea,db,eb]
  | mul _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    refine ⟨.mul a b,fun e u x hx => ?_⟩
    obtain ⟨da,ea⟩ := ha e u x hx
    obtain ⟨db,eb⟩ := hb e u x hx
    simp [term,Expr.Defined,Expr.eval,da,ea,db,eb]
  | sin _ ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.sin a,fun e u x hx => ?_⟩
    obtain ⟨da,ea⟩ := ha e u x hx
    simp [term,Expr.Defined,Expr.eval,da,ea]

def reciprocal : Expr := .div (.nat 1) .var
def sq (u : Expr) : Expr := .mul u u
def damping : Expr := .exp (.sub (.nat 0) (.div (.nat 1) (sq (sq .var))))
def factor (inward : Bool) : Expr := bif inward then .sub (.nat 0) .var else .var

/-- The two flat templates differ only in the sign preceding x. -/
def flat (a : Template) (inward : Bool) (e : ℕ) : Expr :=
  .mul (.mul (factor inward) (sq (a.term e reciprocal))) damping

def entire (a : Template) (e : ℕ) : Expr := a.term e .var

theorem flat_pr (a : Template) (s : Bool) : Primrec (fun e => (a.flat s e).code) := by
  have h := a.term_pr reciprocal
  have hs : Primrec (fun e => (sq (a.term e reciprocal)).code) :=
    Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp h h)
  have ha : Primrec (fun e => (Expr.mul (factor s) (sq (a.term e reciprocal))).code) :=
    Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp (.const _) hs)
  exact Primrec₂.natPair.comp (.const 4) (Primrec₂.natPair.comp ha (.const _))

theorem entire_pr (a : Template) : Primrec (fun e => (a.entire e).code) :=
  a.term_pr .var

variable {a : Template} {Q : ℕ → ℝ → ℝ}

theorem Represents.flat_regular (h : a.Represents Q) (s : Bool) (e : ℕ) :
    (a.flat s e).Regular := by
  intro x hx
  have hr : reciprocal.Defined x := by simp [reciprocal,Expr.Defined,Expr.eval,hx]
  have hd := (h e reciprocal x hr).1
  cases s <;> simp [flat,damping,factor,sq,Expr.Defined,Expr.eval,hd,hx]

theorem Represents.flat_field (h : a.Represents Q) (s : Bool) (e : ℕ) :
    (a.flat s e).field = signedField (if s then -1 else 1) (Q e) := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have hr : reciprocal.Defined x := by simp [reciprocal,Expr.Defined,Expr.eval,hx]
  have he := (h e reciprocal x hr).2
  rw [show reciprocal.eval x = x⁻¹ by simp [reciprocal,Expr.eval]] at he
  have h4 : x^4 = x*x*(x*x) := by ring
  cases s <;> simp [flat,damping,factor,sq,Expr.field,hx,Expr.eval,he,signedField,
    damp_eq _ hx,h4,pow_two]

theorem Represents.flat_odd (h : a.Represents Q) (hq : Encodes U Q) (s : Bool) (e : ℕ) :
    FlatOdd (a.flat s e) := by
  refine ⟨⟨h.flat_regular s e,?_⟩,?_,?_⟩ <;> rw [h.flat_field]
  · exact hq.smooth _ _
  · exact hq.odd _ _
  · exact (hq.amplitude _ _).flat_damp

theorem Represents.entire_field (h : a.Represents Q) (hz : Q e 0 = 0) :
    (a.entire e).field = Q e := by
  funext x
  by_cases hx : x = 0
  · simp [hx,hz]
  · simp only [Expr.field,hx,↓reduceIte]
    exact (h e .var x trivial).2

theorem Represents.fast_entire (h : a.Represents Q) (hf : EntireGASFamily U Q) (e : ℕ) :
    FastEntire (a.entire e) := by
  have hd : (a.entire e).Regular := fun x _ => (h e .var x trivial).1
  refine ⟨⟨hd,?_⟩,?_⟩ <;> rw [h.entire_field (hf.zero e)]
  · exact (hf.analytic e).contDiff
  · exact ⟨hf.entire e,hf.odd e,hf.deriv e,hf.las e,hf.forward e,hf.decay e⟩

end Template

/-- One fixed pair of sine templates. Only the flat family uses division
and exponential, through the displayed substitution and damping in `flat`. -/
structure Classification (a b : Template) : Prop where
  curve : ∃ Q, Encodes U Q ∧ a.Represents Q
  entireFamily : ∃ F, EntireGASFamily U F ∧ b.Represents F
  flat : ∀ s e, FlatOdd (a.flat s e)
  entire : ∀ e, FastEntire (b.entire e)
  isolation : ∀ s, Complete SigmaTwo (fun e => Isolated (a.flat s e).field)
  las : Complete SigmaTwo (fun e => LAS (a.flat true e).field)
  ls : Complete PiTwo (fun e => LS (a.flat false e).field)
  gas : Complete PiOne (fun e => GAS (a.flat true e).field)
  gasEntire : Complete PiOne (fun e => GAS (b.entire e).field)

/-- All five parameter sets are many-one complete, with the same enumerable
relation and no hypothesis on the decidability of compact zero tests. -/
theorem fixed_families : ∃ a b : Template, Classification a b := by
  obtain ⟨Q,hq⟩ := encode_relation enumerable
  obtain ⟨F,hf⟩ := entireFamily_of_curve hq.ring hq.even hq.empty hq.large
  obtain ⟨a,ha⟩ := Template.of_ring hq.ring
  obtain ⟨b,hb⟩ := Template.of_ring hf.ring
  refine ⟨a,b,⟨Q,hq,ha⟩,⟨F,hf,hb⟩,ha.flat_odd hq,hb.fast_entire hf,?_,?_,?_,?_,?_⟩
  · intro s
    apply finite_complete.congr
    intro e
    rw [ha.flat_field]
    exact (hq.isolated_iff e (by split <;> norm_num)).symm
  · apply finite_complete.congr
    intro e
    rw [ha.flat_field]
    exact (hq.las_iff_finite e).symm
  · apply infinite_complete.congr
    intro e
    rw [ha.flat_field]
    exact (hq.ls_iff_infinite e).symm
  · apply empty_complete.congr
    intro e
    rw [ha.flat_field]
    exact (hq.gas_iff_empty e).symm
  · apply empty_complete.congr
    intro e
    rw [hb.entire_field (hf.zero e)]
    exact (hf.gas_iff e).symm

/-- The complete parameter problem yields reductions into the literal range
of the template compiler, including its regularity promise. -/
theorem Complete.range_hard {C : (ℕ → Prop) → Prop} {D P : Expr → Prop} {A : ℕ → Expr}
    (h : Complete C (fun e => P (A e))) (hc : Primrec (fun e => (A e).code))
    (hd : ∀ e, D (A e)) : HardFor C (fun a => D a ∧ a ∈ Set.range A) P := by
  intro p hp
  obtain ⟨f,hf,he⟩ := h.2 p hp
  exact ⟨A ∘ f,hc.to_comp.comp hf,fun e => ⟨⟨hd _,f e,rfl⟩,he e⟩⟩

theorem Classification.hardness {a b : Template} (h : Classification a b) :
    HardFor SigmaTwo (fun x => FlatOdd x ∧ x ∈ Set.range (a.flat true))
      (fun x => Isolated x.field) ∧
    HardFor SigmaTwo (fun x => FlatOdd x ∧ x ∈ Set.range (a.flat true))
      (fun x => LAS x.field) ∧
    HardFor PiTwo (fun x => FlatOdd x ∧ x ∈ Set.range (a.flat false))
      (fun x => LS x.field) ∧
    HardFor PiOne (fun x => FlatOdd x ∧ x ∈ Set.range (a.flat true))
      (fun x => GAS x.field) ∧
    HardFor PiOne (fun x => FastEntire x ∧ x ∈ Set.range b.entire)
      (fun x => GAS x.field) :=
  ⟨(h.isolation true).range_hard (a.flat_pr true) (h.flat true),
    h.las.range_hard (a.flat_pr true) (h.flat true),
    h.ls.range_hard (a.flat_pr false) (h.flat false),
    h.gas.range_hard (a.flat_pr true) (h.flat true),
    h.gasEntire.range_hard b.entire_pr h.entire⟩

end Scalar.FixedFamilies
