import Max.Arithmetic.QuadraticCrossings
import Max.Arithmetic.FourLogDescent

/-! Weighted height limits along an affine line. The 16 signed sums
give linear tests even when some weights vanish. -/

namespace Max.Arithmetic.FourLogHeightCuts

open FourLogProjection FourLogDescent QuadraticCrossings

set_option autoImplicit false

private def signs : List (Fin 4 → Bool) :=
  let bits := [false, true]
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.map fun d => ![a, b, c, d]

private theorem all_signs (s : Fin 4 → Bool) : s ∈ signs := by
  have bit (i : Fin 4) : s i ∈ [false, true] := by cases s i <;> simp
  exact List.mem_flatMap.mpr ⟨_, bit 0, List.mem_flatMap.mpr ⟨_, bit 1,
    List.mem_flatMap.mpr ⟨_, bit 2, List.mem_map.mpr ⟨_, bit 3, by funext i; fin_cases i <;> rfl⟩⟩⟩⟩

private def row (h : Fin 4 → ℕ) (s : Fin 4 → Bool) : Vector4 :=
  fun i => if s i then h i else -(h i : ℤ)

private lemma row_max (h : Fin 4 → ℕ) (z : Vector4) :
    (∀ s, dot (row h s) z ≤ (cost h z : ℤ)) ∧
    ∃ s, dot (row h s) z = (cost h z : ℤ) := by
  have size (s : Fin 4 → Bool) (i) : ((row h s i * z i).natAbs : ℤ) =
      (z i).natAbs * (h i : ℤ) := by
    simp only [Int.natAbs_mul, row]
    split <;> simp [mul_comm]
  constructor
  · intro s
    have each (i) : row h s i * z i ≤ (z i).natAbs * (h i : ℤ) := by
      rw [← size s i]; omega
    unfold dot cost
    simp only [Nat.cast_add, Nat.cast_mul]
    exact add_le_add (add_le_add (each 0) (each 1)) (add_le_add (each 2) (each 3))
  · let s := fun i => decide (0 ≤ z i)
    refine ⟨s, ?_⟩
    have each (i) : row h s i * z i = (z i).natAbs * (h i : ℤ) := by
      rw [← size s i, Int.natCast_natAbs, abs_of_nonneg]
      simp only [row, s, decide_eq_true_eq]
      split
      · exact mul_nonneg (by omega) (by assumption)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp [dot, cost, each]

/-- A point of the sublevel set adjacent to a violation must be the
last admissible integer for at least one of the signed sums. The list
can contain duplicates and points violating a different signed sum. -/
def heightCuts (h : Fin 4 → ℕ) (u a : Vector4) (cap : ℕ) : List ℤ :=
  signs.flatMap fun s => cuts 0 (dot (row h s) u) (dot (row h s) a - cap)

theorem flatMap_length {α β : Type} (l : List α) (f : α → List β) {n : ℕ}
    (hf : ∀ x, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih (hf x)

theorem heightCuts_length (h : Fin 4 → ℕ) (u a : Vector4) (cap : ℕ) :
    (heightCuts h u a cap).length ≤ 16 := by
  have one (b c : ℤ) : (cuts 0 b c).length ≤ 1 := by
    simp only [cuts, lt_self_iff_false, if_false]
    split_ifs <;> simp
  exact flatMap_length signs _ (n := 1) (fun _ => one _ _)

theorem height_inside (h : Fin 4 → ℕ) (u a : Vector4) (cap : ℕ) {k j : ℤ}
    (ok : cost h (combine u a k 1) ≤ cap)
    (outside : k ∉ heightCuts h u a cap) (near : j = k - 1 ∨ j = k + 1) :
    cost h (combine u a j 1) ≤ cap := by
  by_contra bad
  obtain ⟨s, eq⟩ := (row_max h (combine u a j 1)).2
  let r := row h s
  have lin (i : ℤ) : 0 * i ^ 2 + dot r u * i + (dot r a - cap) =
      dot (row h s) (combine u a i 1) - cap := by
    simp only [r, dot, combine]
    ring
  refine outside (List.mem_flatMap.mpr ⟨s, all_signs s, mem_cuts 0 (dot r u)
    (dot r a - cap) k ?_ ?_⟩)
  · rw [lin]
    have le := (row_max h (combine u a k 1)).1 s
    omega
  · have pos : 0 < 0 * j ^ 2 + dot r u * j + (dot r a - cap) := by rw [lin, eq]; omega
    rcases near with rfl | rfl
    · exact .inl pos
    · exact .inr pos

end Max.Arithmetic.FourLogHeightCuts
