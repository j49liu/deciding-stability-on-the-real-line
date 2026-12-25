import Scalar.PhaseFaster
import Scalar.PhaseDependent
import Scalar.Lift

/-!
# Inserting a phase

The post list reserves the angles of faster blocks while recursion
changes lower blocks. The weight L controls the speed after those
changes. At the outermost call the post list is empty and L is zero.
-/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s : System} {w y : List ℝ} {a : MExpr} {chk : TubeChecks}

theorem insert (X : World chk) (hs : Tower s w) (hx : Rich X.x (w++y)) (ha : Nice w a)
    {L : Term w.length} (hl : Safe s w L) (hr : Slow w L (value (rate s a))) :
    Output s w a L X.x y := by
  induction hs generalizing a y with
  | empty => exact empty_insert X hx ha hl hr
  | @step s w z g μ v hs h hz ih =>
    have ht := Tower.step hs h hz
    have hw := hs.valid X hx.left.left
    have htop := ht.valid X hx.left
    have hc := (X.good _ hx.left).1
    have hc' := (X.good _ hx.left.left).1
    have hM : Nice (w++z) (.div (rate (g::s) a) (large w z μ)) :=
      (htop.rate ha).div (h.regular.trunc rfl z) ((h.positive z).mono fun _ hp => hp.ne')
    obtain ⟨k,hk⟩ := hM.1.val
    rcases hc.trichotomy k _ hk with ⟨u,_,_,hu⟩|hbig
    · obtain ⟨b,α,hb,hb',hlim⟩ := h.reduce hz hs htop hw hc hc' ha (Bounded.of_tendsto hu.center)
      rcases h.relation hb hlim with ⟨v',hn,he,hj⟩|⟨d,k,P,hP,hslow,he⟩
      · exact h.independent hs hz hx hl hb' (h.enlarge hb hlim hn he hj)
      · rw [List.append_assoc] at hx
        exact h.dependent hs hz hl hb' d k he (ih hx hP h.safe hslow)
    · exact h.faster X hs hz hx ha hl hr hbig

def World.engine (X : World chk) : Engine chk where
  sound s w := Tower s w ∧ Rich X.x w
  valid _ _ h := h.1.valid X h.2
  empty := ⟨.empty,.empty _⟩
  insert := by
    intro s w h a ha
    have hh (F : Term w.length) : Slow w 0 F := by simp [Slow]
    obtain ⟨r,u,hr,hu,M,_,hc,_⟩ := insert X h.1 (y := []) (by simpa using h.2) ha
      (L := 0) ⟨hh _,fun _ => hh _⟩ (hh _)
    exact ⟨r,u,⟨hr,by simpa using hu⟩,M,hc⟩

theorem good_list {n : ℕ} (c : Ang n) (hc : Good c) : Good (List.ofFn c).get := by
  have h (l : List ℝ) (he : l.length = n) (hx : ∀ i : Fin l.length, l.get i = c (i.cast he)) :
      Good l.get := by
    subst n
    have eq : l.get = c := funext hx
    rw [eq]
    exact hc
  exact h _ List.length_ofFn (by intro i; simp; rfl)

theorem solve (chk : TubeChecks) (hg : ∀ w, chk.Good w ↔ Good w.get) :
    Solves Promise Positive := by
  have h : Residual (fun w => Good w.get ∧ chk.Good w) := by
    intro n
    filter_upwards [good_residual n] with c hc
    exact ⟨good_list c hc,(hg _).mpr (good_list c hc)⟩
  obtain ⟨x,hx⟩ := generic_stream h
  exact (World.engine (chk := chk) ⟨x,hx⟩).solves

end Scalar.Tail.Insertion
