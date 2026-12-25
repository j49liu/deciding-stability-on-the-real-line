import Scalar.ChartRules

/-! # Recursive enumerability of the chart rules -/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Primrec
open scoped Tubes

variable {α : Type} [Primcodable α]

private theorem singleton_pr {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) :
    Primrec (fun a => [f a]) := list_cons.comp hf (const _)

private theorem item_pr : Primrec₂ item :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp fst)).pair snd))

private theorem leaf_pr : Primrec leaf := by
  have ha : Primrec (fun p : Head × MExpr => trim p.1.1 p.2) :=
    trim_pr.comp (fst.comp fst) snd
  exact (const _).pair (item_pr.comp fst (ha.pair (ha.pair (singleton_pr snd))))

private theorem input_pr : Primrec input := by
  have ha : Primrec (fun p : Head × ℕ => slot p.1.1 p.2) :=
    slot_pr.comp (fst.comp fst) snd
  exact (const _).pair (item_pr.comp fst (ha.pair (ha.pair (const _))))

private theorem two_pr {k : α → ℕ} {a b : α → MExpr} (hk : Primrec k)
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun p => two (k p) (a p) (b p)) :=
  Primrec.ite (Primrec.eq.comp hk (const 0)) (add_pr.comp ha hb)
    (Primrec.ite (Primrec.eq.comp hk (const 1)) (sub_pr.comp ha hb) (mul_pr.comp ha hb))

private theorem one_pr : Primrec₂ one := by
  have h := sin_pr.comp (div_pr.comp (Primrec.id (α := MExpr)) (const (.nat 2)))
  have hc : Primrec cosGate := sub_pr.comp (const _) (mul_pr.comp (const _) (mul_pr.comp h h))
  exact Primrec.ite (Primrec.eq.comp fst (const 0)) (sin_pr.comp snd)
    (Primrec.ite (Primrec.eq.comp fst (const 1)) (hc.comp snd) (exp_pr.comp snd))

private theorem binary_pr : Primrec binary := by
  have h : Primrec (fun p : (Head × ℕ) × Body × Body => p.1.1) := fst.comp fst
  have k : Primrec (fun p : (Head × ℕ) × Body × Body => p.1.2) := snd.comp fst
  have u : Primrec (fun p : (Head × ℕ) × Body × Body => p.2.1) := fst.comp snd
  have v : Primrec (fun p : (Head × ℕ) × Body × Body => p.2.2) := snd.comp snd
  exact (list_cons.comp (item_pr.comp h u) (singleton_pr (item_pr.comp h v))).pair
    (item_pr.comp h ((two_pr k (fst.comp u) (fst.comp v)).pair
      ((two_pr k (fst.comp (snd.comp u)) (fst.comp (snd.comp v))).pair
        (list_append.comp (snd.comp (snd.comp u)) (snd.comp (snd.comp v))))))

private theorem unary_pr : Primrec unary :=
  (singleton_pr (item_pr.comp (fst.comp fst) snd)).pair
    (item_pr.comp (fst.comp fst)
      ((one_pr.comp (snd.comp fst) (fst.comp snd)).pair
        ((one_pr.comp (snd.comp fst) (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))))

private theorem recip_pr : Primrec recip := div_pr.comp (const _) .id

private theorem inverse_pr : Primrec inverse := by
  have h : Primrec (fun p : (Head × Body) × Split => p.1.1) := fst.comp fst
  have u : Primrec (fun p : (Head × Body) × Split => p.1.2) := snd.comp fst
  have hn := fst.comp (snd.comp h)
  exact (list_cons.comp (item_pr.comp h u) (singleton_pr
    ((fst.comp h).pair (hn.pair ((list_range.comp hn).pair ((fst.comp u).pair snd)))))).pair
      (item_pr.comp h ((recip_pr.comp (fst.comp u)).pair
        ((recip_pr.comp (fst.comp (snd.comp u))).pair
          (list_cons.comp (recip_pr.comp (fst.comp snd))
            (list_append.comp (snd.comp (snd.comp u)) (snd.comp snd))))))

private theorem compose_pr : Primrec compose := by
  have h : Primrec (fun p : (Head × Rows) × Body × Split => p.1.1) := fst.comp fst
  have w : Primrec (fun p : (Head × Rows) × Body × Split => p.1.2) := snd.comp fst
  have u : Primrec (fun p : (Head × Rows) × Body × Split => p.2.1) := fst.comp snd
  have v : Primrec (fun p : (Head × Rows) × Body × Split => p.2.2) := snd.comp snd
  have d := fst.comp h
  have n := fst.comp (snd.comp h)
  have l := list_length.comp w
  have m := masked_pr.comp (n.pair ((snd.comp (snd.comp h)).pair w))
  have m' := masked_pr.comp (n.pair ((const []).pair w))
  exact (list_cons.comp (d.pair (l.pair (m'.pair u))) (singleton_pr (d.pair (l.pair
      (m.pair ((fst.comp u).pair v)))))).pair (item_pr.comp h
      ((pull_pr.comp (d.pair (w.pair (fst.comp (snd.comp u))))).pair
        ((pull_pr.comp (d.pair (w.pair (fst.comp v)))).pair
          (list_append.comp (snd.comp (snd.comp u)) (snd.comp v)))))

private theorem remove_pr : Primrec remove := by
  have h : Primrec (fun p : Removal => p.1.1) := fst.comp fst
  have i : Primrec (fun p : Removal => p.1.2.1) := fst.comp (snd.comp fst)
  have m : Primrec (fun p : Removal => p.1.2.2) := snd.comp (snd.comp fst)
  have u : Primrec (fun p : Removal => p.2.1.1) := fst.comp (fst.comp snd)
  have z : Primrec (fun p : Removal => p.2.1.2) := snd.comp (fst.comp snd)
  have v : Primrec (fun p : Removal => p.2.2) := snd.comp snd
  have j := slot_pr.comp (fst.comp h) i
  have hz := (fst.comp h).pair ((fst.comp (snd.comp h)).pair
    ((singleton_pr i).pair ((fst.comp u).pair z)))
  have hout := Primrec.ite (member_pr.comp i (snd.comp (snd.comp h)))
    (div_pr.comp (fst.comp (snd.comp v)) (Tubes.nat_pr.comp m))
    (div_pr.comp (fst.comp (snd.comp u)) j)
  exact (list_cons.comp (item_pr.comp h u) (list_cons.comp hz
    (singleton_pr (item_pr.comp h v)))).pair (item_pr.comp h
      ((div_pr.comp (fst.comp u) j).pair (hout.pair
        (list_append.comp (list_append.comp (snd.comp (snd.comp u)) (snd.comp z))
          (snd.comp (snd.comp v))))))

private theorem checked_re (T : Identities) : REPred (checked T) := by
  have h : Primrec (fun p : Removal => p.1.1) := fst.comp fst
  have i : Primrec (fun p : Removal => p.1.2.1) := fst.comp (snd.comp fst)
  have m : Primrec (fun p : Removal => p.1.2.2) := snd.comp (snd.comp fst)
  have u : Primrec (fun p : Removal => p.2.1.1.1) := fst.comp (fst.comp (fst.comp snd))
  have z : Primrec (fun p : Removal => p.2.1.2.1) := fst.comp (snd.comp (fst.comp snd))
  have v : Primrec (fun p : Removal => p.2.2.1) := fst.comp (snd.comp snd)
  have d := fst.comp h
  have n := fst.comp (snd.comp h)
  have j := slot_pr.comp d i
  have a := div_pr.comp u j
  have hd := diff_pr.comp (d.pair (n.pair (i.pair a)))
  have he := sub_pr.comp (add_pr.comp (mul_pr.comp (Tubes.nat_pr.comp m) a) (mul_pr.comp j hd)) v
  have h₁ := clip_pr.comp (d.pair (n.pair ((singleton_pr i).pair z)))
  have h₂ := clip_pr.comp (d.pair (n.pair ((const []).pair he)))
  exact Search.both (nat_lt.comp i n).computablePred.to_re
    (Search.both (nat_lt.comp (const 0) m).computablePred.to_re
      (Search.both (Search.pre T.re h₁) (Search.pre T.re h₂)))

theorem valid_re (T : Identities) : REPred (Valid T) := by
  apply Derivation.re
  exact Tubes.either (generated_re leaf_pr (true_re _))
    (Tubes.either (generated_re input_pr (nat_lt.comp snd (fst.comp (snd.comp fst))).computablePred.to_re)
    (Tubes.either (generated_re binary_pr (true_re _))
    (Tubes.either (generated_re unary_pr (true_re _))
    (Tubes.either (generated_re inverse_pr (true_re _))
    (Tubes.either (generated_re compose_pr (true_re _))
      (generated_re remove_pr (checked_re T)))))))

end Scalar.Tail.Asymptotic.Face
