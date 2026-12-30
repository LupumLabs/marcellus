import Max.Hypotheses.PolyMax.Balance.Variation.Descartes

/-! # Affine multipliers and minority coefficients

An affine factor in the coefficients costs at most one additional
pivot. Two pivots at each minority slope erase that coefficient while
preserving the remaining signs.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {a c : ι → ℝ} {B : List ℝ}

theorem Aligned.scale (h : Aligned a c B) (r : ℝ) :
    Aligned a (fun i => c i * r) B := by
  intro i j
  rw [show c i * r * multiplier B (a i) * (c j * r * multiplier B (a j)) =
      c i * multiplier B (a i) * (c j * multiplier B (a j)) * r ^ 2 by ring]
  exact mul_nonneg (h i j) (sq_nonneg _)

/-- An affine modulation of the coefficients costs at most one pivot. -/
theorem Aligned.affine (h : Aligned a c B) (u v : ℝ) :
    ∃ L : List ℝ, L.length ≤ B.length + 1 ∧ Aligned a (fun i => c i * (u + v * a i)) L := by
  by_cases hv : v = 0
  · exact ⟨B, Nat.le_succ _, by simpa [hv] using h.scale u⟩
  let b := -u / v
  refine ⟨b :: B, le_rfl, ?_⟩
  have e (i : ι) : c i * (u + v * a i) * multiplier (b :: B) (a i) =
      c i * -v * multiplier B (a i) * (b - a i)^2 := by
    have eq : u + v * a i = -v * (b - a i) := by unfold b; field_simp; ring
    rw [eq]
    simp only [multiplier, List.map_cons, List.prod_cons]
    ring
  intro i j
  rw [e, e, mul_mul_mul_comm]
  exact mul_nonneg (h.scale (-v) i j) (by positivity)

/-- Every entry in `I` can be discarded at a cost of two factors,
regardless of repeated slopes or cancellations. -/
theorem aligned_outside (a : ι → ℝ) (I : Finset ι)
    (same : ∀ i ∉ I, ∀ j ∉ I, 0 ≤ c i * c j) :
    ∃ B : List ℝ, B.length = 2 * I.card ∧ Aligned a c B := by
  let A := I.toList.map a
  let B := A ++ A
  have eq (s : ℝ) : multiplier B s = multiplier A s ^ 2 := by
    simp [multiplier, B, sq]
  have zero (i : ι) (hi : i ∈ I) : multiplier B (a i) = 0 := by
    rw [eq, sq_eq_zero_iff]
    exact List.prod_eq_zero (List.mem_map.mpr
      ⟨a i, List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩, sub_self _⟩)
  refine ⟨B, by simp [B, A, two_mul], fun i j => ?_⟩
  by_cases hi : i ∈ I
  · simp [zero i hi]
  by_cases hj : j ∈ I
  · simp [zero j hj]
  rw [mul_mul_mul_comm, eq, eq]
  exact mul_nonneg (same i hi j hj) (by positivity)

/-- A signed power sum whose coefficients carry one affine multiplier
has at most twice the minority count plus one zeros, including marks. -/
theorem count_affine [Fintype ι] {β u v : ℝ} {w : ι → ℝ}
    (hb : 0 < β) (active : Detects a c) (I : Finset ι)
    (same : ∀ i ∉ I, ∀ j ∉ I, 0 ≤ w i * w j)
    (affine : ∀ i, c i = w i * (u + v * a i))
    (T U : Finset ℝ) (sub : U ⊆ T)
    (pos : ∀ x ∈ T, ∀ i, 0 < 1 + a i * x)
    (roots : ∀ x ∈ T, ∑ i, c i * value β (a i) x = 0)
    (marks : ∀ x ∈ U, ∑ i, c i * tangent β (a i) x = 0) :
    T.card + U.card ≤ 2 * I.card + 1 := by
  obtain ⟨B, size, h⟩ := aligned_outside a I same
  obtain ⟨L, cost, ok⟩ := h.affine u v
  rw [← funext affine] at ok
  rw [size] at cost
  exact (count_of_aligned hb active ok T U sub pos roots marks).trans cost

end
end Max.Hypotheses.PolyMax.PowerKernel
