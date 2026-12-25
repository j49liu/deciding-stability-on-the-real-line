import Scalar.RecurrenceData

/-! Chain rule for the lifted triangular velocities. -/

noncomputable section
namespace Scalar.Tail

open Real Filter

theorem cosGate_eval (a : MExpr) (x : MExpr.Point) :
    (cosGate a).eval x = Real.cos (a.eval x) := by
  simp only [cosGate,MExpr.eval,Nat.cast_one,Nat.cast_ofNat]
  have h := Real.cos_two_mul' (a.eval x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith [Real.sin_sq_add_cos_sq (a.eval x/2)]

theorem along_defined {a : MExpr} {v : List MExpr} {x : MExpr.Point}
    (ha : a.Defined x) (hv : ∀ b ∈ v, b.Defined x) : (along v a).Defined x := by
  induction a with
  | nat => trivial
  | var i =>
    simp only [along]
    cases h : (MExpr.nat 1 :: v)[i]? with
    | none => trivial
    | some b =>
      rcases List.mem_cons.mp (List.mem_of_getElem? h) with rfl|hb
      · trivial
      · exact hv b hb
  | add a b ia ib | sub a b ia ib => exact ⟨ia ha.1,ib ha.2⟩
  | mul a b ia ib => exact ⟨⟨ia ha.1,ha.2⟩,⟨ha.1,ib ha.2⟩⟩
  | div a b ia ib =>
    exact ⟨⟨⟨ia ha.1,ha.2.1⟩,⟨ha.1,ib ha.2.1⟩⟩,⟨ha.2.1,ha.2.1⟩,mul_ne_zero ha.2.2 ha.2.2⟩
  | sin a ia => exact ⟨by simp [cosGate,MExpr.Defined,MExpr.eval]; exact ha,ia ha⟩
  | exp a ia => exact ⟨ha,ia ha⟩

theorem along_deriv {v : List MExpr} {x : ℝ → MExpr.Point} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun u => x u i)
      ((((MExpr.nat 1 :: v)[i]?).getD (.nat 0)).eval (x t)) t)
    {a : MExpr} (ha : a.Defined (x t)) :
    HasDerivAt (fun u => a.eval (x u)) ((along v a).eval (x t)) t := by
  induction a with
  | nat n => simpa [along,MExpr.eval] using hasDerivAt_const t (n:ℝ)
  | var i => exact h i
  | add _ _ ia ib => exact (ia ha.1).add (ib ha.2)
  | sub _ _ ia ib => exact (ia ha.1).sub (ib ha.2)
  | mul _ _ ia ib => exact (ia ha.1).mul (ib ha.2)
  | div _ _ ia ib =>
    have he := (ia ha.1).div (ib ha.2.1) ha.2.2
    rw [sq] at he
    exact he
  | sin _ ia => rw [along,MExpr.eval,cosGate_eval]; exact (ia ha).sin
  | exp _ ia => exact (ia ha).exp

theorem truncate_eval {n : ℕ} {w : List ℝ} (hw : w.length = n)
    (a : MExpr) (t : ℝ) (z : List ℝ) :
    (truncate n a).eval (point t (w++z)) = a.eval (point t w) := by
  induction a with
  | nat => rfl
  | var i =>
    rw [truncate]
    split
    · rename_i h
      simp only [point,MExpr.eval,← List.cons_append]
      rw [List.getElem?_append_left (by simp; omega)]
    · rename_i h
      simp only [point,MExpr.eval]
      rw [List.getElem?_eq_none (by simp; omega)]
      simp
  | _ => simp only [truncate,MExpr.eval, *]

theorem velocity_length (s : System) : (velocity s).length = dim s := by
  induction s <;> simp [dim,velocity, *]

theorem truncation (s : System) (w z : List ℝ) (t : ℝ) (hw : w.length = dim s)
    (a : MExpr) (ha : a ∈ velocity s) :
    a.eval (point t (w++z)) = a.eval (point t w) := by
  induction s generalizing w z with
  | nil => simp [velocity] at ha
  | cons g s ih =>
    rw [dim] at hw
    let u := w.take (dim s)
    let v := w.drop (dim s)
    have hu : u.length = dim s := by simp [u, hw]
    have he : w = u ++ v := (List.take_append_drop _ _).symm
    rw [he,List.append_assoc]
    rw [velocity] at ha
    rcases List.mem_append.mp ha with h|h
    · exact (ih u _ hu h).trans (ih u v hu h).symm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    rw [truncate_eval hu,truncate_eval hu]

def motion (s : System) (t : ℝ) (w : Vec (dim s)) : Vec (dim s) :=
  fun i => (((velocity s)[i.val]?).getD (.nat 0)).eval (point t (List.ofFn w))

theorem path_deriv {s : System} {t : ℝ} {w : ℝ → Vec (dim s)}
    (h : HasDerivAt w (motion s t (w t)) t) (g : List MExpr)
    (hg : regularOn g t (List.ofFn (w t))) :
    HasDerivAt (fun u => vals g u (List.ofFn (w u)))
      (rates s g t (List.ofFn (w t))) t := by
  apply hasDerivAt_pi.mpr
  intro j
  apply along_deriv (v := velocity s) (x := fun u => point u (List.ofFn (w u)))
    _ (hg (g.get j) (List.get_mem _ _))
  intro i
  cases i with
  | zero => simpa [point,MExpr.eval] using hasDerivAt_id' t
  | succ i =>
    by_cases hi : i < dim s
    · simpa only [point,List.getElem?_cons_succ,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some,
        motion] using hasDerivAt_pi.mp h ⟨i,hi⟩
    · have hv : (velocity s).length ≤ i := by rw [velocity_length]; omega
      simp [point,hi,List.getElem?_eq_none hv,MExpr.eval]
      exact hasDerivAt_const _ _

variable {m n : ℕ}

theorem append_ofFn (x : Vec m) (y : Vec n) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  congr 2
  · exact funext fun i => Fin.append_left x y i
  · exact funext fun i => Fin.append_right x y i

theorem append_continuous {x : ℝ → Vec m} {y : ℝ → Vec n}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => Fin.append (x t) (y t)) := by
  apply continuous_pi
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp hx
  | right i => simp only [Fin.append_right]; exact (continuous_apply i).comp hy

theorem append_dist (x u : Vec m) (y v : Vec n) :
    dist x u ≤ dist (Fin.append x y) (Fin.append u v) ∧
    dist y v ≤ dist (Fin.append x y) (Fin.append u v) := by
  simp only [dist_eq_norm]
  constructor <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr <;> intro i
  · simpa only [Pi.sub_apply,Fin.append_left] using
      norm_le_pi_norm (Fin.append x y - Fin.append u v) (Fin.castAdd n i)
  · simpa only [Pi.sub_apply,Fin.append_right] using
      norm_le_pi_norm (Fin.append x y - Fin.append u v) (Fin.natAdd m i)

theorem motion_append (s : System) (g : List MExpr) (t : ℝ) (x : Vec (dim s)) (z : Vec g.length) :
    motion (g :: s) t (Fin.append x z) = Fin.append (motion s t x) (rates s g t (List.ofFn x)) := by
  ext i
  change Fin (dim s + g.length) at i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    simp only [motion,velocity,dim,Fin.val_castAdd,append_ofFn]
    have hi : i.val < (velocity s).length := by rw [velocity_length]; exact i.isLt
    rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    exact truncation s (List.ofFn x) (List.ofFn z) t List.length_ofFn _ (List.getElem_mem hi)
  | right i =>
    rw [Fin.append_right]
    simp only [motion,velocity,dim,Fin.val_natAdd,append_ofFn]
    rw [List.getElem?_append_right (by rw [velocity_length]; omega),
      velocity_length,Nat.add_sub_cancel_left,List.getElem?_map,
      List.getElem?_eq_getElem i.isLt]
    exact truncate_eval (w := List.ofFn x) List.length_ofFn (along (velocity s) (g.get i)) t (List.ofFn z)

theorem append_deriv {s : System} {g : List MExpr} {w : ℝ → Vec (dim s)} {z : ℝ → Vec g.length}
    {t : ℝ} (hw : HasDerivAt w (motion s t (w t)) t)
    (hz : HasDerivAt z (rates s g t (List.ofFn (w t))) t) :
    HasDerivAt (fun u => Fin.append (w u) (z u))
      (motion (g::s) t (Fin.append (w t) (z t))) t := by
  rw [motion_append]
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact hasDerivAt_pi.mp hw i
  | right i => simp only [Fin.append_right]; exact hasDerivAt_pi.mp hz i

end Scalar.Tail
