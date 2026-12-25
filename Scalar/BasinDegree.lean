import Scalar.BasinUpper
import Scalar.BasinReduction

/-!
# The degree of approximation of finite basin endpoints

A single search for the first failed membership test on a dyadic grid
approximates either radius. The converse reduction reads the answer at
precision two for the right radius of a field in the fixed family.
-/

namespace Scalar
noncomputable section

open Set Real
open scoped ContDiff Computability

/-- Both positive and negative half-lines are parametrized by positive
distance from zero. The left endpoint is the negative of the left radius. -/
def sideRadius (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  (if d = 0 then rightRadius f else leftRadius f).toReal

theorem BoundedSink.sideRadius_spec {a : Expr} (ha : BoundedSink a) (d : ℕ) :
    0 < sideRadius a.field d ∧
      ∀ t : ℝ, 0 < t → (sidePoint d t ∈ Basin a.field ↔ t < sideRadius a.field d) := by
  have hf := (ha.1.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have hi := ha.2.1.isolated hf a.field_zero
  let r := if d = 0 then rightRadius a.field else leftRadius a.field
  have hr : 0 < r := by
    dsimp [r]
    split
    · exact hi.rightRadius_pos
    · exact hi.leftRadius_pos
  have h (t : ℝ) (ht : 0 < t) :
      sidePoint d t ∈ Basin a.field ↔ (t : EReal) < r := by
    rw [mem_basin_iff_radii hf a.field_zero ha.2.1]
    have ht' : ((-t : ℝ) : EReal) < 0 := by exact_mod_cast neg_neg_of_pos ht
    by_cases hd : d = 0
    · simp only [sidePoint, r, hd, ite_true, and_iff_right (ht'.trans hi.leftRadius_pos)]
    · simp only [sidePoint, r, hd, ite_false, neg_neg, and_iff_left (ht'.trans hi.rightRadius_pos)]
  have hne : r ≠ ⊤ := by
    intro htop
    obtain ⟨C,hC⟩ := ha.2.2.exists_norm_le
    have ht : 0 < |C|+1 := by positivity
    have hm := (h _ ht).mpr (by rw [htop]; exact EReal.coe_lt_top _)
    have hle := hC _ hm
    have hnorm : ‖sidePoint d (|C|+1)‖ = |C|+1 := by
      rw [Real.norm_eq_abs]
      unfold sidePoint
      split <;> simp only [abs_neg, abs_of_pos ht]
    linarith [le_abs_self C]
  have heq : (↑(sideRadius a.field d) : EReal) = r :=
    EReal.coe_toReal hne (ne_of_gt (bot_lt_of_lt hr))
  constructor
  · exact EReal.coe_pos.mp (heq.symm ▸ hr)
  · intro t ht
    rw [h t ht, ← heq, EReal.coe_lt_coe_iff]

namespace Endpoint

/-- Positive dyadic represented by its predecessor numerator and precision. -/
def dyadic (n p : ℕ) : ℝ := ((n:ℝ)+1) / 2^p

/-- The code supplied to an endpoint routine contains the expression, side
and precision. Only codes for bounded sinks carry a termination requirement. -/
def Approximates (c : ℕ →. ℕ) : Prop :=
  ∀ a : Expr, BoundedSink a → ∀ d p : ℕ,
    ∃ n ∈ c (Nat.pair a.code (Nat.pair d p)),
      |dyadic n p - sideRadius a.field d| ≤ 1 / 2^p

open Classical in
/-- A zero answer denotes successful termination, matching the convention
of the minimization operator in `Nat.RecursiveIn`. -/
def halting (e : ℕ) : Part ℕ := Part.some (if Machine.Predicate e then 0 else 1)

theorem pow_two_primrec : Primrec (fun p : ℕ => 2^p) := by
  rw [Primrec.nat_iff]
  simpa [Nat.unpaired] using Nat.Primrec.pow.comp
    ((Nat.Primrec.const 2).pair Nat.Primrec.id)

/-- Encode a query about one grid point as a single natural number. -/
private def decodeQuery (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a := x.unpair.1.unpair
  (a.1, a.2.unpair.1, x.unpair.2, 2^a.2.unpair.2 - 1)

private theorem decode_primrec : Primrec decodeQuery := by
  have h₁ := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have h₂ := Primrec.unpair.comp (Primrec.snd.comp h₁)
  exact (Primrec.fst.comp h₁).pair ((Primrec.fst.comp h₂).pair
    ((Primrec.snd.comp Primrec.unpair).pair
      (Primrec.nat_sub.comp (pow_two_primrec.comp (Primrec.snd.comp h₂)) (.const 1))))

theorem dyadic_eq (n p : ℕ) :
    ((n:ℝ)+1) / (((2^p-1 : ℕ):ℝ) + 1) = dyadic n p := by
  rw [Nat.cast_sub (by exact Nat.two_pow_pos _ : 1 ≤ 2^p), Nat.cast_one,
    sub_add_cancel, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem exists_least_grid {R : ℝ} (hR : 0 < R) (p : ℕ) :
    ∃ n, R ≤ dyadic n p ∧ (∀ m < n, dyadic m p < R) ∧
      |dyadic n p - R| ≤ 1 / 2^p := by
  have hex : ∃ n, R ≤ dyadic n p := by
    obtain ⟨n, hn⟩ := exists_nat_gt (R * 2^p)
    exact ⟨n, (le_div_iff₀ (by positivity : 0 < (2:ℝ)^p)).mpr (by linarith)⟩
  let n := Nat.find hex
  have hn : R ≤ dyadic n p := Nat.find_spec hex
  have hm : ∀ m < n, dyadic m p < R := fun m h => lt_of_not_ge (Nat.find_min hex h)
  refine ⟨n, hn, hm, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  have hn' : (n:ℝ) / 2^p ≤ R := by
    cases hnval : n with
    | zero => simpa using hR.le
    | succ n =>
      simpa [dyadic] using (hm n (by omega)).le
  rw [dyadic, add_div]
  linarith

/-- A halting oracle makes the first failed membership test observable. -/
theorem upper (h : CompactFailures) : ∃ c, Approximates c ∧ c ≤ᵀ halting := by
  obtain ⟨b, hb, hspec⟩ := h.rational
  obtain ⟨f, hf, hiff⟩ := bounded_matrix hb
  have hquery : Nat.RecursiveIn {halting} (fun x => halting (f (decodeQuery x))) :=
    ((Nat.RecursiveIn.oracle halting (Set.mem_singleton _)).comp
      (Primrec.nat_iff.mp (hf.comp decode_primrec)).recursiveIn).of_eq (fun x => by simp)
  refine ⟨_, ?_, RecursiveIn.iff_nat.mpr hquery.rfind⟩
  intro a ha d p
  obtain ⟨hpos, hside⟩ := ha.sideRadius_spec d
  let q := Nat.pair a.code (Nat.pair d p)
  have htest (n : ℕ) : ¬Machine.Predicate (f (decodeQuery (Nat.pair q n))) ↔
      dyadic n p < sideRadius a.field d := by
    rw [← hiff, ← hside _ (by unfold dyadic; positivity)]
    simpa only [decodeQuery, q, Nat.unpair_pair, dyadic_eq] using hspec a ha.1 d n (2^p-1)
  obtain ⟨n, hn, hm, hacc⟩ := exists_least_grid hpos p
  refine ⟨n, Nat.mem_rfind.mpr ⟨?_, ?_⟩, hacc⟩
  · have hyes := of_not_not (mt (htest n).mp (not_lt.mpr hn))
    change true ∈ (fun m => decide (m = 0)) <$> halting (f (decodeQuery (Nat.pair q n)))
    simp [halting, hyes]
  · intro m hmn
    have hno := (htest m).mpr (hm m hmn)
    change false ∈ (fun j => decide (j = 0)) <$> halting (f (decodeQuery (Nat.pair q m)))
    simp [halting, hno]

private theorem sideRadius_eq {a : Expr} (ha : BoundedSink a) {R : ℝ} (hr : 0 < R)
    (hb : Basin a.field = Ioo (-R) R) : sideRadius a.field 0 = R := by
  obtain ⟨hpos, hs⟩ := ha.sideRadius_spec 0
  have hh (x : ℝ) (hx : 0 < x) : x < R ↔ x < sideRadius a.field 0 := by
    have hl : -R < x := by linarith
    simpa [sidePoint, hb, hl] using hs x hx
  apply le_antisymm
  · exact le_of_not_gt (fun h => (lt_irrefl _ ((hh _ hr).mpr h)))
  · exact le_of_not_gt (fun h => (lt_irrefl _ ((hh _ hpos).mp h)))

/-- Any oracle returning valid approximations on the promise solves the
halting problem, irrespective of its behavior on other codes. -/
theorem lower {c : ℕ →. ℕ} (hc : Approximates c) : halting ≤ᵀ c := by
  obtain ⟨a, R, ha, hd, h⟩ := basin_reduction
  let q := fun e => Nat.pair (a e).code (Nat.pair 0 2)
  have hq : Computable q := Primrec₂.natPair.to_comp.comp ha (Computable.const _)
  let post := fun n : ℕ => if n < 2 then 0 else 1
  have hp : Primrec post := Primrec.ite (Primrec.nat_lt.comp Primrec.id (.const 2))
    (.const 0) (.const 1)
  have hs : Nat.RecursiveIn {c} (fun e => c (q e)) :=
    ((Nat.RecursiveIn.oracle c (Set.mem_singleton _)).comp
      ((Partrec.nat_iff.mp hq.partrec).recursiveIn)).of_eq (fun x => by simp; exact Part.bind_some (q x) c)
  apply RecursiveIn.iff_nat.mpr
  apply ((Primrec.nat_iff.mp hp).recursiveIn.comp hs).of_eq
  intro e
  obtain ⟨n, hn, hacc⟩ := hc (a e) (hd e) 0 2
  rw [sideRadius_eq (hd e) (h.pos e) (h.basin e), dyadic] at hacc
  rw [Part.eq_some_iff.mpr hn]
  simp only [Part.coe_some]
  change Part.bind (Part.some n) (fun j => Part.some (post j)) = halting e
  rw [Part.bind_some]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hacc
  by_cases he : Machine.Predicate e
  · have hlt : (n:ℝ) < 2 := by linarith [h.small_of_halt he]
    have hn' : n < 2 := by exact_mod_cast hlt
    simp [halting, post, he]; omega
  · have hle : (2:ℝ) ≤ n := by linarith [h.nonhalt e he]
    have hn' : 2 ≤ n := by exact_mod_cast hle
    simp [halting, post, he]; omega

theorem degree (h : CompactFailures) :
    (∃ c, Approximates c ∧ c ≤ᵀ halting) ∧ ∀ c, Approximates c → halting ≤ᵀ c :=
  ⟨upper h, fun _ => lower⟩

end Endpoint
end
end Scalar
