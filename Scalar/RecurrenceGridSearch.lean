import Scalar.RecurrencePi

/-! # Enumerating the finite angular covering certificates -/

namespace Scalar.Tail.Search

open Primrec Numeric Real

theorem grid_pr : Primrec₂ grid := by
  let F (x : ℕ × ℕ) (s : ℕ × List (List ℕ)) :=
    (List.range (8 * (x.1+1))).flatMap fun i => s.2.map (i :: ·)
  have hF : Primrec₂ F := by
    have hr : Primrec fun t : (ℕ × ℕ) × ℕ × List (List ℕ) => List.range (8 * (t.1.1+1)) :=
      list_range.comp (nat_mul.comp (const 8) (succ.comp (fst.comp fst)))
    exact list_flatMap hr (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) snd).to₂).to₂
  refine (nat_rec' snd (const [[]]) hF).of_eq ?_
  rintro ⟨N,n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [F] at ih ⊢; rw [ih]; rfl

variable {α : Type} [Primcodable α]
    {n N j : α → ℕ} {Z : α → RBox} {p : α → List QCode}
    {H ε ρ τ : α → QCode} {l : α → List ℕ}

private theorem hit_re_aux (hZ : Primrec Z) (hp : Primrec p) (hH : Primrec H) (he : Primrec ε)
    (hr : Primrec ρ) (hN : Primrec N) (hl : Primrec l) (ht : Primrec τ) (hj : Primrec j)
    {u v : α → ℕ} (hu : Primrec u) (hv : Primrec v) :
    REPred fun x => Hit (Z x) (p x) (H x) (ε x) (ρ x) (N x) (l x) (τ x) (j x) (u x - (v x : ℤ)) := by
  have hb := (list_getD (natQ 0,natQ 0)).comp hZ hj
  have hq := (list_getD (natQ 0)).comp hp hj
  have hi := (list_getD 0).comp hl hj
  have hd := invQ_pr.comp (natQ_pr.comp (succ.comp hN))
  have hc := addQ_pr.comp (addQ_pr.comp (mulQ_pr.comp he hH) hr) hd
  have h₁ := addQ_pr.comp (mulQ_pr.comp (natQ_pr.comp hi) hd) (mulQ_pr.comp ht hq)
  have h₂ := mulQ_pr.comp (const (natQ 2)) (subQ_pr.comp (natQ_pr.comp hu) (natQ_pr.comp hv))
  have hleft := linear h₂ (subQ_pr.comp h₁ (addQ_pr.comp (fst.comp hb) hc))
  have hright := linear (negQ_pr.comp h₂) (subQ_pr.comp (snd.comp hb) (addQ_pr.comp h₁ hc))
  apply (both hleft hright).of_eq
  intro x
  simp only [Hit,lower,upper,cell,clearance,mesh,neg_val,add_val,sub_val,mul_val,nat_val,
    Nat.cast_succ,inv_val,Int.cast_sub,Int.cast_natCast]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem hit_re (hZ : Primrec Z) (hp : Primrec p) (hH : Primrec H) (he : Primrec ε)
    (hr : Primrec ρ) (hN : Primrec N) (hl : Primrec l) (ht : Primrec τ) (hj : Primrec j) :
    REPred fun x => ∃ m, Hit (Z x) (p x) (H x) (ε x) (ρ x) (N x) (l x) (τ x) (j x) m := by
  let P (x : α) (k : ℕ × ℕ) :=
    Hit (Z x) (p x) (H x) (ε x) (ρ x) (N x) (l x) (τ x) (j x) (k.1 - (k.2 : ℤ))
  have hs : REPred (fun t : α × ℕ × ℕ => P t.1 t.2) :=
    hit_re_aux (hZ.comp fst) (hp.comp fst) (hH.comp fst) (he.comp fst) (hr.comp fst)
      (hN.comp fst) (hl.comp fst) (ht.comp fst) (hj.comp fst) (fst.comp snd) (snd.comp snd)
  apply (someP (P := P) hs).of_eq
  intro x
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,hk⟩
  · rintro ⟨m,hm⟩
    exact ⟨(m.toNat,(-m).toNat),by simpa only [P,Int.toNat_sub_toNat_neg] using hm⟩

private theorem all_hit_re (hn : Primrec n) (hZ : Primrec Z) (hp : Primrec p) (hH : Primrec H)
    (he : Primrec ε) (hr : Primrec ρ) (hN : Primrec N) (hl : Primrec l) (ht : Primrec τ) :
    REPred fun x => 0 < val (τ x) ∧ val (τ x) < val (H x) ∧
      ∀ j ∈ List.range (n x), ∃ m, Hit (Z x) (p x) (H x) (ε x) (ρ x) (N x) (l x) (τ x) j m := by
  apply both (pos ht)
  apply both (smaller ht hH)
  apply every (list_range.comp hn)
  exact hit_re (hZ.comp fst) (hp.comp fst) (hH.comp fst) (he.comp fst) (hr.comp fst)
      (hN.comp fst) (hl.comp fst) (ht.comp fst) snd

private theorem time_re (hn : Primrec n) (hZ : Primrec Z) (hp : Primrec p) (hH : Primrec H)
    (he : Primrec ε) (hr : Primrec ρ) (hN : Primrec N) (hl : Primrec l) :
    REPred fun x => ∃ τ : QCode, 0 < val τ ∧ val τ < val (H x) ∧
      ∀ j ∈ List.range (n x), ∃ m, Hit (Z x) (p x) (H x) (ε x) (ρ x) (N x) (l x) τ j m := by
  apply someP
  exact all_hit_re (hn.comp fst) (hZ.comp fst) (hp.comp fst) (hH.comp fst)
    (he.comp fst) (hr.comp fst) (hN.comp fst) (hl.comp fst) snd

theorem grid_re (hn : Primrec n) (hZ : Primrec Z) (hp : Primrec p) (hH : Primrec H)
    (he : Primrec ε) (hr : Primrec ρ) (hN : Primrec N) :
    REPred fun x => GridCover (n x) (Z x) (p x) (H x) (ε x) (ρ x) (N x) := by
  unfold GridCover
  apply both (Primrec.eq.comp (list_length.comp hZ) hn).computablePred.to_re
  apply every (grid_pr.comp hN hn)
  exact time_re (hn.comp fst) (hZ.comp fst) (hp.comp fst) (hH.comp fst)
    (he.comp fst) (hr.comp fst) (hN.comp fst) snd

end Scalar.Tail.Search
