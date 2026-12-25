import Scalar.AnalyticScale

/-!
# Effective recognition of finite limits for meromorphic outputs
-/

namespace Scalar.Recognition
open Filter Scalar.Right Series Expr.Compiler Numeric Nat
open scoped Topology

def InBase (a : Expr) := ∃ ha : a.Regular, j (elt ha) ∈ M

theorem inBase_iff {a : Expr} (ha : a.Regular) : InBase a ↔ j (elt ha) ∈ M :=
  ⟨fun ⟨_,h⟩ ↦ h,fun h ↦ ⟨ha,h⟩⟩

def trial (g : Nat.Partrec.Code) (x z : ℕ) :=
  accepts g (bin 4 (monomial z.unpair.1).code x) z.unpair.2

def answer (z : ℕ) : ℕ := if z.unpair.1 ≤ (unpack z.unpair.2).1 then 1 else 0

theorem trial_pr (g : Nat.Partrec.Code) : PrimrecRel (trial g) :=
  (accepts_pr g).comp ((bin_pr 4).comp
    (monomial_pr.comp (Primrec.fst.comp (Primrec.unpair.comp .snd))) .fst)
      (Primrec.snd.comp (Primrec.unpair.comp .snd))

theorem answer_pr : Primrec answer :=
  Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.fst.comp (unpack_pr.comp (Primrec.snd.comp Primrec.unpair)))) (.const _) (.const _)

theorem nonzero_finite (sc : Schanuel) :
    Solves (fun a ↦ InBase a ∧ ¬ ∀ x, x ≠ 0 → a.eval x = 0) Finite := by
  obtain ⟨g,hg⟩ := sc.germ
  obtain ⟨s,hs,hfind⟩ := find_witness (trial_pr g)
  have hr := hs.map (answer_pr.comp Primrec.snd).to₂.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hr)
  refine ⟨c,fun a h ↦ ?_⟩
  obtain ⟨⟨ha,hm⟩,hn⟩ := h
  obtain ⟨m,hs'⟩ := analytic_shift sc ha hm
  obtain ⟨z,hz⟩ := accepts_complete hg hs' (analytic_descent _ hs') (shift_isolated hn hs')
  have htrial : trial g a.code (pair m z) := by rw [trial,unpair_pair]; exact hz
  obtain ⟨i,hi,hv⟩ := hfind _ ⟨_,htrial⟩
  have he : Finite a ↔ i.unpair.1 ≤ (unpack i.unpair.2).1 :=
    accepted_iff sc ha (meromorphic sc ha hm) hg hv
  rw [hc]
  exact ⟨_,(Part.mem_map_iff _).mpr ⟨i,hi,rfl⟩,by simp [answer,he]⟩

theorem finite_of_base (sc : Schanuel) : Solves InBase Finite := by
  obtain ⟨g,hg⟩ := sc.germRegular.negate
  have h : Solves InBase (fun a ↦ ¬ ∀ x, x ≠ 0 → a.eval x = 0) :=
    ⟨g,fun a ⟨ha,_⟩ ↦ hg a ha⟩
  apply h.branch (nonzero_finite sc) 1 (fun _ h hn ↦ ⟨h,hn⟩)
  intro a _ hn
  refine iff_of_true rfl ⟨_,analyticAt_const (v := 0),?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact not_not.mp hn x (show 0 < x from hx).ne'

end Scalar.Recognition
