import Mathlib

/-! Adjoining all positive integral roots of one exponential. -/
noncomputable section
namespace Scalar.Descent
open IntermediateField Polynomial

variable {K : Type} [Field K] [CharZero K] {S E : IntermediateField ℚ K} {x y : K}

theorem intersection (h : S ≤ E) (ht : Transcendental E y)
    (hx : x ∈ adjoin S ({y} : Set K)) (he : x ∈ E) : x ∈ S := by
  obtain ⟨p,q,hx⟩ := (mem_adjoin_simple_iff S x).mp hx
  by_cases hz : aeval y q = 0
  · rw [hx,hz,div_zero]; exact S.zero_mem
  have hq : q ≠ 0 := fun e => hz (by rw [e,map_zero])
  let ι := (inclusion h).toRingHom
  have hι (r : Polynomial S) : aeval y (r.map ι) = aeval y r := by
    rw [aeval_def,eval₂_map,aeval_def]
    rfl
  have heq : C (⟨x,he⟩ : E) * q.map ι = p.map ι := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,aeval_C,hι,hι]
    exact (eq_div_iff hz).mp hx
  let n := q.natDegree
  have hn : (q.coeff n : K) ≠ 0 := fun hh =>
    leadingCoeff_ne_zero.mpr hq (Subtype.ext hh)
  have hh := congrArg (fun t : Polynomial E => t.coeff n) heq
  simp only [coeff_C_mul,coeff_map] at hh
  have h' : x = (p.coeff n : K) / (q.coeff n : K) :=
    (eq_div_iff hn).mpr (congrArg Subtype.val hh)
  rw [h']
  exact S.div_mem (p.coeff n).property (q.coeff n).property

def rad (S : IntermediateField ℚ K) (Y : ℕ+ → K) :=
  (adjoin S (Set.range Y)).restrictScalars ℚ

theorem base_le (S : IntermediateField ℚ K) (Y : ℕ+ → K) : S ≤ rad S Y :=
  fun x hx => (adjoin S (Set.range Y)).algebraMap_mem ⟨x,hx⟩

theorem gen_mem (S : IntermediateField ℚ K) (Y : ℕ+ → K) (i : ℕ+) : Y i ∈ rad S Y :=
  subset_adjoin S _ (Set.mem_range_self i)

variable {Y : ℕ+ → K}

theorem rad_le {T : IntermediateField ℚ K} (hs : S ≤ T) (hy : ∀ i, Y i ∈ T) : rad S Y ≤ T := by
  intro a ha
  refine IntermediateField.adjoin_induction S (p := fun a _ => a ∈ T)
    ?_ (fun z => hs z.property) (fun _ _ _ _ => T.add_mem)
    (fun _ _ => T.inv_mem) (fun _ _ _ _ => T.mul_mem) ha
  rintro _ ⟨i,rfl⟩
  exact hy i

def Compatible (Y : ℕ+ → K) : Prop := ∀ i j : ℕ+, Y (i*j) ^ (j:ℕ) = Y i

theorem Compatible.include (h : Compatible Y) (S : IntermediateField ℚ K) (i j : ℕ+) :
    adjoin S ({Y i} : Set K) ≤ adjoin S ({Y (i*j)} : Set K) := by
  apply adjoin_simple_le_iff.mpr
  rw [← h i j]
  exact pow_mem (mem_adjoin_simple_self _ _) _

theorem Compatible.finite (h : Compatible Y) (hx : x ∈ rad S Y) :
    ∃ i, x ∈ adjoin S ({Y i} : Set K) := by
  refine IntermediateField.adjoin_induction S
    (p := fun x _ => ∃ i, x ∈ adjoin S ({Y i} : Set K)) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,mem_adjoin_simple_self _ _⟩
  · intro z
    exact ⟨1,(adjoin S ({Y 1} : Set K)).algebraMap_mem z⟩
  · rintro a b _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i*j,(adjoin S _).add_mem (h.include S i j hi) (by rw [mul_comm]; exact h.include S j i hj)⟩
  · rintro a _ ⟨i,hi⟩
    exact ⟨i,(adjoin S _).inv_mem hi⟩
  · rintro a b _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i*j,(adjoin S _).mul_mem (h.include S i j hi) (by rw [mul_comm]; exact h.include S j i hj)⟩

theorem Compatible.trans (h : Compatible Y) (ht : Transcendental E (Y 1)) (i : ℕ+) :
    Transcendental E (Y i) := by
  intro hi
  apply ht
  have h1 := h 1 i
  rw [one_mul] at h1
  rw [← h1]
  exact hi.pow _

end Scalar.Descent
