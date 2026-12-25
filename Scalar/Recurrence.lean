import Scalar.RecurrenceCompiler
import Scalar.RecurrenceGridSearch

/-!
# Effective recurrence of triangular phase systems

The search guesses one row per phase block. It computes the velocity lists
and checks each certificate using the enumeration of tube guards. Acceptance
implies visits at arbitrarily late times. Completeness holds at admissible
points with good prefixes.
-/

namespace Scalar.Tail
namespace Search
open Numeric Primrec Machine

def rawChecks (chk : TubeChecks) (x : Input) : Prop :=
  let a := x.2.2.2
  let n := x.2.1.length
  let Z := a.1.2
  let i := a.2.1.1
  let p := a.2.2.1
  let H := a.2.2.2.1
  let ε := a.2.2.2.2.1
  let ρ := a.2.2.2.2.2.1
  let N := a.2.2.2.2.2.2
  i < n ∧ 0 < val H ∧ 0 < val ε ∧ 0 < val ρ ∧
    GridCover n Z p H ε ρ N ∧ chk.ok (rawGuard x)

theorem rawChecks_spec (chk : TubeChecks) (s : System) (g : List MExpr) (W : RBox) (a : Params) :
    rawChecks chk (codes (velocity s),codes g,W,a) ↔ Checks chk s g W a := by
  simp only [rawChecks,rawGuard_spec,Checks,show (codes g).length = g.length from List.length_map _]

theorem rawChecks_re (chk : TubeChecks) : REPred (rawChecks chk) := by
  have h : Primrec fun x : Input => x.2.2.2 := snd.comp (snd.comp snd)
  have hn : Primrec fun x : Input => x.2.1.length := list_length.comp (fst.comp snd)
  have hZ := snd.comp (fst.comp h)
  have hi := fst.comp (fst.comp (snd.comp h))
  have hp := snd.comp (snd.comp h)
  have hH := snd.comp hp
  have he := snd.comp hH
  have hr := snd.comp he
  have hg := grid_re hn hZ (fst.comp hp) (fst.comp hH) (fst.comp he) (fst.comp hr) (snd.comp hr)
  exact both (nat_lt.comp hi hn).computablePred.to_re (both (pos (fst.comp hH))
    (both (pos (fst.comp he)) (both (pos (fst.comp hr)) (both hg (pre chk.re rawGuard_pr)))))

abbrev Row := List ℕ × Params × ℕ
abbrev State := List ℕ × RBox × Bool
abbrev Request := List (List ℕ) × RBox

def update (f : Input → ℕ) (r : Row) (x : State) : State :=
  (extend x.1 r.1,target r.2.1,
    x.2.2 && boundedHalts (f (x.1,r.1,x.2.1,r.2.1)) r.2.2)

def scan (f : Input → ℕ) (l : List Row) : State :=
  l.foldr (update f) ([],[],true)

theorem update_pr {f : Input → ℕ} (hf : Primrec f) : Primrec₂ (update f) := by
  have hg : Primrec fun p : Row × State => p.1.1 := fst.comp fst
  have hv : Primrec fun p : Row × State => p.2.1 := fst.comp snd
  have hw : Primrec fun p : Row × State => p.2.2.1 := fst.comp (snd.comp snd)
  have ha : Primrec fun p : Row × State => p.1.2.1 := fst.comp (snd.comp fst)
  have hc := hf.comp (hv.pair (hg.pair (hw.pair ha)))
  have ht := list_append.comp (fst.comp (fst.comp ha)) (snd.comp (fst.comp ha))
  exact (extend_pr.comp hv hg).pair (ht.pair (Primrec.and.comp (snd.comp (snd.comp snd))
    (boundedHalts_primrec₂.comp hc (snd.comp (snd.comp fst)))))

set_option synthInstance.maxSize 4096 in
theorem scan_pr {f : Input → ℕ} (hf : Primrec f) : Primrec (scan f) := by
  have h : Primrec₂ (fun _ : List Row => fun p : Row × State => update f p.1 p.2) :=
    (update_pr hf).comp (fst.comp snd) (snd.comp snd)
  exact list_foldr .id (const _) h

def accepted (f : Input → ℕ) (x : Request) : Prop :=
  ∃ l : List Row, l.map Prod.fst = x.1 ∧ (scan f l).2 = (x.2,true)

theorem accepted_re {f : Input → ℕ} (hf : Primrec f) : REPred (accepted f) := by
  unfold accepted
  apply someP
  have h : Primrec fun l : List Row => l.map Prod.fst := list_map .id (fst.comp snd).to₂
  exact ((Primrec.eq.comp (h.comp snd) (fst.comp fst)).and
    (Primrec.eq.comp (snd.comp ((scan_pr hf).comp snd)) ((snd.comp fst).pair (const true)))).computablePred.to_re

variable {f : Input → ℕ} {chk : TubeChecks}
    (he : ∀ x, rawChecks chk x ↔ Predicate (f x))

theorem velocity_scan (s : System) (l : List Row) (hl : l.map Prod.fst = sysCode s) :
    (scan f l).1 = codes (velocity s) := by
  induction s generalizing l with
  | nil =>
    have h : l = [] := List.map_eq_nil_iff.mp hl
    rw [h]
    rfl
  | cons g s ih =>
    cases l with
    | nil => cases hl
    | cons r l =>
      obtain ⟨hg,hs⟩ := List.cons.inj hl
      change extend (scan f l).1 r.1 = _
      rw [ih l hs,hg]
      exact extend_spec s g

include he in
theorem sound (s : System) (W : RBox) (h : accepted f (sysCode s,W)) :
    Certified chk s W := by
  induction s generalizing W with
  | nil =>
    obtain ⟨l,hl,hw⟩ := h
    have h : l = [] := List.map_eq_nil_iff.mp hl
    subst l
    exact (congrArg Prod.fst hw).symm
  | cons g s ih =>
    obtain ⟨l,hl,hw⟩ := h
    cases l with
    | nil => cases hl
    | cons r l =>
      obtain ⟨hg,hs⟩ := List.cons.inj hl
      change (update f r (scan f l)).2 = (W,true) at hw
      let U := (scan f l).2.1
      have ht : target r.2.1 = W := congrArg Prod.fst hw
      have hh := congrArg Prod.snd hw
      simp only [update,Bool.and_eq_true] at hh
      rw [velocity_scan s l hs,hg] at hh
      refine ⟨U,r.2.1,ht.symm,(rawChecks_spec ..).mp ((he _).mpr (boundedTrace_sound hh.2)),
        ih U ⟨l,hs,?_⟩⟩
      exact Prod.ext rfl hh.1

include he in
theorem complete (s : System) (W : RBox) (h : Certified chk s W) :
    accepted f (sysCode s,W) := by
  induction s generalizing W with
  | nil =>
    rw [Certified] at h
    subst W
    exact ⟨[],rfl,rfl⟩
  | cons g s ih =>
    obtain ⟨U,a,rfl,ha,hu⟩ := h
    obtain ⟨l,hl,hx⟩ := ih U hu
    obtain ⟨t,ht⟩ := (predicate_iff_exists_bound _).mp ((he _).mp ((rawChecks_spec ..).mpr ha))
    refine ⟨(codes g,a,t)::l,congrArg (List.cons (codes g)) hl,?_⟩
    change (update f (codes g,a,t) (scan f l)).2 = (target a,true)
    change (scan f l).2 = (U,true) at hx
    simp only [update,velocity_scan s l hl,hx]
    exact Prod.ext rfl ((Bool.and_eq_true _ _).mpr ⟨rfl,ht⟩)

end Search

open Search

theorem visit_search (h : TubeChecks) :
    ∃ p : List (List ℕ) × RBox → Prop, REPred p ∧
      ∀ s W, (p (sysCode s,W) → Visits s W) ∧
        (∀ w, Admissible s w → PrefixGood h s w → inBox w W → p (sysCode s,W)) := by
  obtain ⟨f,hf,he⟩ := bounded_matrix (rawChecks_re h)
  exact ⟨accepted f,accepted_re hf,fun s W =>
    ⟨fun h => (sound he s W h).robust.visits,
      fun _ ha hg hw => complete he s W (ha.certified h hg hw)⟩⟩

end Scalar.Tail
