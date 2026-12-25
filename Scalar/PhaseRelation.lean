import Scalar.PhaseSpeed

/-! # Selecting an integer relation for the new limiting frequency -/

noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology
variable {s : System} {w : List ℝ} {g : List MExpr} {b μ : MExpr} {v : Vec g.length} {α : ℝ}

def old (g : List MExpr) (b : MExpr) (i : Fin g.length) : Fin (g++[b]).length := ⟨i,by simp⟩
def last (g : List MExpr) (b : MExpr) : Fin (g++[b]).length := ⟨g.length,by simp⟩


private theorem new_frequency {n m : ℕ} (h : m = n+1) {v : Vec n}
    (hv : Nonresonant v) (α : ℝ) :
    (∃ u : Vec m, Nonresonant u ∧ u (Fin.cast h.symm (Fin.last n)) = α ∧
      ∀ i : Fin n, u (Fin.cast h.symm i.castSucc) = v i) ∨
    (∃ (d : ℕ+) (k : Fin n → ℤ), α = ∑ i, (k i : ℝ) * (v i / (d:ℝ))) := by
  subst m
  let u : Vec (n+1) := Fin.snoc v α
  have he : u (Fin.last n) = α := Fin.snoc_last _ _
  have hf (i : Fin n) : u i.castSucc = v i := Fin.snoc_castSucc _ _ _
  by_cases hu : Nonresonant u
  · exact Or.inl ⟨u,hu,he,hf⟩
  right
  unfold Nonresonant at hu
  push Not at hu
  obtain ⟨l,hl,h⟩ := hu
  rw [Fin.sum_univ_castSucc] at h
  simp only [he,hf] at h
  let q := l (Fin.last n)
  have hq : q ≠ 0 := by
    intro he
    have hn : (fun i : Fin n => l i.castSucc) ≠ 0 := by
      intro hz
      apply hl
      funext i
      cases i using Fin.lastCases with
      | last => exact he
      | cast i => exact congrFun hz i
    exact hv _ hn (by simpa [show l (Fin.last n) = 0 from he] using h)
  let d : ℕ+ := ⟨q.natAbs,Int.natAbs_pos.mpr hq⟩
  let k (i : Fin n) : ℤ := -q.sign * l i.castSucc
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  have hd' : (d:ℝ) = (q.sign:ℝ) * (q:ℝ) := by
    have h' := congrArg (Int.cast : ℤ → ℝ) (Int.sign_mul_self q)
    rw [Int.cast_mul,Int.cast_natCast] at h'
    exact h'.symm
  refine ⟨d,k,?_⟩
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [eq_div_iff hd,hd']
  simp only [k,Int.cast_mul,Int.cast_neg,mul_assoc,← Finset.mul_sum]
  change ∑ i : Fin n, (l i.castSucc : ℝ) * v i + (q:ℝ)*α = 0 at h
  rw [eq_neg_of_add_eq_zero_left h]
  ring


private theorem rat_value (q : ℚ) (p : Point w.length) :
    value (rational (rationalCode q)) p = (q:ℝ) := by
  rw [value,rational_eval,val_rationalCode]

private theorem rat_rate (q : ℚ) (p : Point w.length) :
    value (rate s (rational (rationalCode q))) p = 0 := by
  simp [value,rate,rational,Tail.along,MExpr.eval]

private theorem rate_sub_mul (x a : MExpr) (q : ℚ) (p : Point w.length) :
    value (rate s (.sub x (.mul (rational (rationalCode q)) a))) p =
      value (rate s x) p - (q:ℝ) * value (rate s a) p := by
  change value (rate s x) p - (value (rate s (rational (rationalCode q))) p * value a p +
    value (rational (rationalCode q)) p * value (rate s a) p) = _
  rw [rat_value,rat_rate,zero_mul,zero_add]

private theorem subtract_terms (hl : Level s w g μ v) (hb : Nice w b)
    (hlim : Tendsto (fun p => value (rate s b) p / value μ p) (tube w.get) (𝓝 α))
    (d : ℕ+) (k : Fin g.length → ℤ) (I : Finset (Fin g.length)) :
    ∃ P, Nice w P ∧
      (∀ p : Point w.length, value b p = value P p +
        ∑ i ∈ I, (k i : ℝ) * (value (g.get i) p / (d:ℝ))) ∧
      Tendsto (fun p => value (rate s P) p / value μ p) (tube w.get)
        (𝓝 (α - ∑ i ∈ I, (k i : ℝ) * (v i / (d:ℝ)))) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨b,hb,fun _ => by simp,by simpa using hlim⟩
  | insert i I hi ih =>
    obtain ⟨x,hx,hv,ht⟩ := ih
    let q : ℚ := (k i : ℚ)/(d:ℚ)
    let c := rational (rationalCode q)
    have hq : (q:ℝ) = (k i:ℝ)/(d:ℝ) := by simp [q]
    refine ⟨.sub x (.mul c (g.get i)),hx.sub ((Nice.rat w q).mul (hl.nice i)),?_,?_⟩
    · intro p
      change value b p = value x p - value c p * value (g.get i) p + _
      rw [hv p,Finset.sum_insert hi,rat_value,hq]
      ring
    · rw [Finset.sum_insert hi,show α - ((k i:ℝ)*(v i/(d:ℝ)) + ∑ j ∈ I,
          (k j : ℝ)*(v j/(d:ℝ))) =
        (α - ∑ j ∈ I, (k j : ℝ)*(v j/(d:ℝ))) - (q:ℝ)*v i by rw [hq]; ring]
      apply (ht.sub ((hl.lim i).const_mul (q:ℝ))).congr'
      exact Eventually.of_forall fun p => by simp only [c,rate_sub_mul]; ring

theorem Level.relation (hl : Level s w g μ v) (hb : Nice w b)
    (hlim : Tendsto (fun p => value (rate s b) p / value μ p) (tube w.get) (𝓝 α)) :
    (∃ u : Vec (g++[b]).length, Nonresonant u ∧ u (last g b) = α ∧ ∀ i, u (old g b i) = v i) ∨
    (∃ (d : ℕ+) (k : Fin g.length → ℤ) (P : MExpr), Nice w P ∧ Slow w (inv w μ) (value (rate s P)) ∧
       ∀ p : Point w.length, value b p = value P p + ∑ i, (k i : ℝ) * (value (g.get i) p / (d:ℝ))) := by
  rcases new_frequency (m := (g++[b]).length) (by simp) hl.irr α with h|⟨d,k,hk⟩
  · exact Or.inl h
  obtain ⟨P,hP,he,ht⟩ := subtract_terms hl hb hlim d k Finset.univ
  rw [← hk,sub_self] at ht
  exact Or.inr ⟨d,k,P,hP,by simpa only [Slow,inv,← div_eq_inv_mul] using ht,he⟩

end Scalar.Tail.Insertion
