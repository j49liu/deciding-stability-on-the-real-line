import Scalar.NullspaceProgram

/-! # The pivot coordinates of the integer kernel basis

Each output vector has a coordinate on which it is the only nonzero vector.
Eliminating a single pivot preserves these coordinates on all surviving rows. -/

namespace Scalar.Relations.Program

variable {n : ℕ} {B : Mat} {r p b : Row}

@[simp] theorem val_plus (x y : Entry) : val (plus x y) = val x + val y := by
  simp [val, plus]
  ring

@[simp] theorem val_minus (x y : Entry) : val (minus x y) = val x - val y := by
  simp [val, minus]
  ring

@[simp] theorem val_times (x y : Entry) : val (times x y) = val x * val y := by
  simp [val, times]
  ring

theorem val_dot (n : ℕ) (b r : Row) :
    val (dot n b r) = vec n b ⬝ᵥ vec n r := by
  let f := fun i => val (b.getD i (0,0)) * val (r.getD i (0,0))
  have h (l : List ℕ) : val (l.foldr
      (fun i s => plus (times (b.getD i (0,0)) (r.getD i (0,0))) s) (0,0)) =
      (l.map f).sum := by
    induction l with
    | nil => simp [val]
    | cons x l ih => simp only [List.foldr_cons, val_plus, val_times, ih, List.map_cons,
        List.sum_cons, f]
  rw [dot, h, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  rfl

theorem hits_iff : hits n r b = true ↔ vec n b ⬝ᵥ vec n r ≠ 0 := by
  rw [← val_dot]
  simp [hits, val, sub_eq_zero]

theorem vec_unit (n j : ℕ) (i : Fin n) :
    vec n (unit n j) i = if i.val = j then 1 else 0 := by
  rw [vec, unit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
  by_cases h : i.val = j <;> simp [h, val]

theorem vec_combine (n : ℕ) (r p b : Row) :
    vec n (combine n r p b) =
    (vec n p ⬝ᵥ vec n r) • vec n b - (vec n b ⬝ᵥ vec n r) • vec n p := by
  funext i
  simp only [vec, combine, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, val_minus, val_times, val_dot,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

@[simp] theorem mem_other : b ∈ other B p ↔ b ∈ B ∧ b ≠ p := by
  simp [other]

structure Pivots (n : ℕ) (B : Mat) : Prop where
  width : ∀ b ∈ B, b.length = n
  unique : B.Nodup
  coord : ∀ b ∈ B, ∃ i, vec n b i ≠ 0 ∧ ∀ c ∈ B, c ≠ b → vec n c i = 0

theorem initial_pivots (n : ℕ) : Pivots n (initial n) where
  width b hb := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp [unit]
  unique := by
    apply List.nodup_range.map_on
    intro j hj k _ eq
    have hj' : j < n := List.mem_range.mp hj
    have hv := congrArg (fun b => vec n b ⟨j,hj'⟩) eq
    by_contra hn
    simp [vec_unit, hn] at hv
  coord b hb := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    refine ⟨⟨j,List.mem_range.mp hj⟩,by simp [vec_unit],?_⟩
    intro c hc hn
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    have h : j ≠ k := fun he => hn (congrArg _ he.symm)
    simp [vec_unit,h]

theorem Pivots.project (h : Pivots n B) (hm : p ∈ B)
    (hn : vec n p ⬝ᵥ vec n r ≠ 0) : Pivots n (project n r B p) := by
  have H (b : Row) (hb : b ∈ other B p) : ∃ i, vec n (combine n r p b) i ≠ 0 ∧
      ∀ c ∈ other B p, c ≠ b → vec n (combine n r p c) i = 0 := by
    obtain ⟨hb',hbp⟩ := mem_other.mp hb
    obtain ⟨i,hi,ho⟩ := h.coord b hb'
    have hp := ho p hm hbp.symm
    refine ⟨i,?_,?_⟩
    · simpa [vec_combine,hp] using mul_ne_zero hn hi
    · intro c hc hc'
      simp [vec_combine,hp,ho c (mem_other.mp hc).1 hc']
  constructor
  · intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    simp [combine]
  · apply List.Nodup.map_on _ (h.unique.filter _)
    intro b hb c hc he
    obtain ⟨i,hi,ho⟩ := H b hb
    by_contra hbc
    exact hi ((congrFun (congrArg (vec n) he) i).trans (ho _ hc (Ne.symm hbc)))
  · intro b hb
    obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,ho⟩ := H b hb₀
    refine ⟨i,hi,?_⟩
    intro c hc hn'
    obtain ⟨c,hc₀,rfl⟩ := List.mem_map.mp hc
    exact ho _ hc₀ fun he => hn' (congrArg _ he)

theorem Pivots.independent (h : Pivots n B) :
    LinearIndependent ℚ (fun i : Fin B.length => vec n (B.get i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨i,hi,ho⟩ := h.coord _ (B.get_mem j)
  have he := congrFun hg i
  rw [Finset.sum_apply, Finset.sum_eq_single j] at he
  · exact (mul_eq_zero.mp he).resolve_right hi
  · intro k _ hkj
    have hn : B.get k ≠ B.get j := (List.nodup_iff_injective_get.mp h.unique).ne hkj
    rw [Pi.smul_apply, ho _ (B.get_mem k) hn, smul_zero]
  · simp

end Scalar.Relations.Program
