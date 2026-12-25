import Scalar.TubeRule

/-! # Enumerating finite proofs from their premises -/

noncomputable section
namespace Scalar.Tail.Tubes
open Primrec Numeric Asymptotic Search

variable {α : Type} [Primcodable α]
  {W : α → RBox} {l : α → List Goal} {k : α → ℕ} {a : α → MExpr}

theorem tag_re (hk : Primrec k) (n : ℕ) : REPred fun x => k x = n :=
  (Primrec.eq.comp hk (const n)).computablePred.to_re

theorem basic_re (I : Identities) (hW : Primrec W) (hl : Primrec l) (hk : Primrec k)
    (ha : Primrec a) : REPred fun x => BasicRule I (W x) (l x) (k x) (a x) := by
  refine either (both (tag_re hk 0) ?_) (either (both (tag_re hk 3) (both
    (mem_re ((const 0).pair ha) hl) (pre I.re ((list_length.comp hW).pair ha)))) ?_)
  · exact every (P := fun x b => (1,b) ∈ l x) (denoms_pr.comp ha)
      (mem_re ((const 1).pair snd) (hl.comp fst))
  · refine either (someR (P := fun x n => 0 < n ∧ (k x,rescale n (a x)) ∈ l x) ?_)
      (both (tag_re hk 0) ?_)
    · exact both (nat_lt.comp (const 0) snd).computablePred.to_re
        (mem_re ((hk.comp fst).pair (rescale_pr.comp snd (ha.comp fst))) (hl.comp fst))
    · refine someR (P := fun x n => ∃ b, 0 < n ∧ (0,b) ∈ l x ∧ a x = rescale n b) ?_
      exact someR (P := fun p : α × ℕ => fun b =>
          0 < p.2 ∧ (0,b) ∈ l p.1 ∧ a p.1 = rescale p.2 b)
        (both (nat_lt.comp (const 0) (snd.comp fst)).computablePred.to_re
          (both (mem_re ((const 0).pair snd) (hl.comp (fst.comp fst)))
            (Primrec.eq.comp (ha.comp (fst.comp fst))
              (rescale_pr.comp (snd.comp fst) snd)).computablePred.to_re))

private def scale_at (l : List Goal) (k : ℕ) (a : MExpr) (p : ℕ × ℕ × MExpr) :=
  let m := p.1
  let n := p.2.1
  let b := p.2.2
  a = monomial m n b ∧ (0,b) ∈ l ∧
  (k = 2 ∨
    (k = 3 ∧ ((b = .nat 0 ∧ m < n) ∨ (4,neg b) ∈ l)) ∨
    (k = 4 ∧ ((b = .nat 0 ∧ n < m) ∨ (4,b) ∈ l)))

theorem scale_re (hl : Primrec l) (hk : Primrec k) (ha : Primrec a) :
    REPred fun x => ScaleRule (l x) (k x) (a x) := by
  have h : REPred (fun x : α × ℕ × ℕ × MExpr => scale_at (l x.1) (k x.1) (a x.1) x.2) := by
    let T := α × ℕ × ℕ × MExpr
    have hm : Primrec fun x : T => x.2.1 := fst.comp snd
    have hn : Primrec fun x : T => x.2.2.1 := fst.comp (snd.comp snd)
    have hb : Primrec fun x : T => x.2.2.2 := snd.comp (snd.comp snd)
    have hz := Primrec.eq.comp hb (const (MExpr.nat 0))
    exact both (Primrec.eq.comp (ha.comp fst) (monomial_pr.comp snd)).computablePred.to_re
      (both (mem_re ((const 0).pair hb) (hl.comp fst))
        (either (tag_re (hk.comp fst) 2)
          (either (both (tag_re (hk.comp fst) 3)
            (either (hz.and (nat_lt.comp hm hn)).computablePred.to_re
              (mem_re ((const 4).pair (neg_pr.comp hb)) (hl.comp fst))))
          (both (tag_re (hk.comp fst) 4)
            (either (hz.and (nat_lt.comp hn hm)).computablePred.to_re
              (mem_re ((const 4).pair hb) (hl.comp fst)))))))
  exact (someR (P := fun x p => scale_at (l x) (k x) (a x) p) h).of_eq fun x => by
    simp only [Prod.exists,ScaleRule,scale_at]

theorem prior_re {s : α → List MExpr}
    (hl : Primrec l) (hk : Primrec k) (hu : Primrec a) (hs : Primrec s) :
    REPred (fun x => Prior (l x) (k x) (a x) (s x)) := by
  refine both (mem_re ((const 2).pair hu) hl) (both
    (either (Primrec.eq.comp hk (const 3)).not.computablePred.to_re
      (mem_re ((const 3).pair hu) hl)) (both
    (either (Primrec.eq.comp hk (const 4)).not.computablePred.to_re
      (mem_re ((const 4).pair hu) hl)) ?_))
  exact every (P := fun x b => (2,b) ∈ l x ∧ (3,b) ∈ l x) hs
    (both (mem_re ((const 2).pair snd) (hl.comp fst)) (mem_re ((const 3).pair snd) (hl.comp fst)))

set_option maxHeartbeats 600000 in
theorem corners_re {n : α → ℕ} {gs : α → List MExpr} (hW : Primrec W)
    (hk : Primrec k) (hn : Primrec n) (hb : Primrec a) (hg : Primrec gs) :
    REPred fun x => Corners (W x) (k x) (n x) (a x) (gs x) := by
  have he := enclose_pr.comp ((code_pr.comp hb).pair ((axial_pr.comp hW).pair hn))
  have hv : PrimrecPred Box.Valid := Primrec.eq.comp (snd.comp snd) (const true)
  exact both (either (Box.pos_pr.comp he).computablePred.to_re (both
    (either (tag_re hk 1) (tag_re hk 3)) (Box.negSign_pr.comp he).computablePred.to_re))
    (every (P := fun x (g : MExpr) => (enclose g.code (axial (W x)) (n x)).Valid) hg
      (hv.comp (enclose_pr.comp ((code_pr.comp snd).pair
        (((axial_pr.comp hW).comp fst).pair (hn.comp fst))))).computablePred.to_re)

abbrev ChartWitness := MExpr × List MExpr × MExpr × MExpr × List MExpr × ℕ

private def chart_at (I : Identities) (C : ChartTests) (W : RBox) (l : List Goal) (k : ℕ)
    (a : MExpr) (p : ChartWitness) :=
  let (u,s,v,b,gs,n) := p
  (0,a) ∈ l ∧ Prior l k u s ∧
    C.chartTest (W.length,s.length,v.code,b.code,gs.map MExpr.code) ∧
    Corners W k n b gs ∧ I.test (W.length,.sub a (.mul u (plug W.length s v)))

private theorem chart_at_re (I : Identities) (C : ChartTests) {p : α → ChartWitness}
    (hW : Primrec W) (hl : Primrec l) (hk : Primrec k) (ha : Primrec a) (hp : Primrec p) :
    REPred fun x => chart_at I C (W x) (l x) (k x) (a x) (p x) := by
  have hu := fst.comp hp
  have hs := fst.comp (snd.comp hp)
  have hv := fst.comp (snd.comp (snd.comp hp))
  have hb := fst.comp (snd.comp (snd.comp (snd.comp hp)))
  have hg := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hp))))
  have hn := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hp))))
  have hd := list_length.comp hW
  have ht := pre C.re (hd.pair ((list_length.comp hs).pair ((code_pr.comp hv).pair
    ((code_pr.comp hb).pair (list_map hg (code_pr.comp₂ .right))))))
  have hi := pre I.re (hd.pair (sub_pr.comp ha (mul_pr.comp hu
    (plug_pr.comp (hd.pair (hs.pair hv))))))
  exact both (mem_re ((const 0).pair ha) hl)
    (both (prior_re hl hk hu hs) (both ht (both (corners_re hW hk hn hb hg) hi)))

theorem chart_re (I : Identities) (C : ChartTests) (hW : Primrec W) (hl : Primrec l)
    (hk : Primrec k) (ha : Primrec a) :
    REPred fun x => ChartRule I C (W x) (l x) (k x) (a x) := by
  refine (someR (P := fun x p => chart_at I C (W x) (l x) (k x) (a x) p)
    (chart_at_re I C (hW.comp fst) (hl.comp fst) (hk.comp fst)
      (ha.comp fst) snd)).of_eq fun x => ?_
  simp only [Prod.exists,ChartRule,chart_at]

theorem rule_re (I : Identities) (C : ChartTests) : REPred (rule I C) :=
  either (basic_re I fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
    (either (scale_re (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
      (chart_re I C fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))

end Scalar.Tail.Tubes
