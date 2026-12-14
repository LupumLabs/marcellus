import Max.Arithmetic.FourLogNonaxial
import Max.Arithmetic.FourLogWidth

/-!. Signed arithmetic bounds for a reduced and repaired basis. -/

namespace Max.Arithmetic.FourLogCapacity

open FourLogProjection FourLogDescent FourLogMinors FourLogReduction FourLogProducer
open FourLogNonaxial FourLogWidth

set_option autoImplicit false

variable {h : Fin 4 → ℕ} {u v : Vector4} {B D : ℕ} {s t : Terms}

private lemma ordered (hd : ∀ i j, i < j → (minor u v i j).natAbs ≤ D) (i j : Fin 4) :
    (minor u v i j).natAbs ≤ D := by
  rcases lt_trichotomy i j with hl | rfl | hg
  · exact hd i j hl
  · simp [minor]
  · rw [show minor u v i j = -minor u v j i by simp [minor, neg_sub], Int.natAbs_neg]
    exact hd j i hg

/-- For each row i, the coefficients (vᵢ,-uᵢ) reconstruct a row of minors. -/
theorem columns (red : Reduced h u v) (hh : ∀ i, 0 < h i) (hu : u ≠ 0)
    (hd : ∀ i j, i < j → (minor u v i j).natAbs ≤ D) (i : Fin 4) :
    (u i).natAbs ≤ D ∧ (v i).natAbs ≤ D := by
  have hr (j) : (combine u v (v i) (-u i) j).natAbs ≤ D := by
    rw [show combine u v (v i) (-u i) j = minor u v j i by unfold combine minor; ring]
    exact ordered hd j i
  have hl := red.coefficient_bound hh hu _ _ hr
  rwa [Int.natAbs_neg, max_comm, max_le_iff] at hl

-- If the sum is too large in one row, its two entries have the same
-- strict sign. Opposite signs in any other row would violate a minor bound.
private lemma row {a b c d : ℤ} (ha : a.natAbs ≤ D) (hb : b.natAbs ≤ D)
    (hbig : D < (a + b).natAbs) (hd : (a * d - c * b).natAbs ≤ D) :
    (c - d).natAbs ≤ (c + d).natAbs := by
  by_contra! hlt
  have hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by omega
  have hcd : (0 < c ∧ d < 0) ∨ (c < 0 ∧ 0 < d) := by omega
  have he : (a * d - c * b).natAbs = (a * d).natAbs + (c * b).natAbs := by
    rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases hcd with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · have had := mul_neg_of_pos_of_neg h₁ h₄
      have hcb := mul_pos h₃ h₂
      omega
    · have had := mul_pos h₁ h₄
      have hcb := mul_neg_of_neg_of_pos h₃ h₂
      omega
    · have had := mul_pos_of_neg_of_neg h₁ h₄
      have hcb := mul_neg_of_pos_of_neg h₃ h₂
      omega
    · have had := mul_neg_of_neg_of_pos h₁ h₄
      have hcb := mul_pos_of_neg_of_neg h₃ h₂
      omega
  rw [he, Int.natAbs_mul, Int.natAbs_mul] at hd
  have h₁ := Nat.le_mul_of_pos_right a.natAbs (show 0 < d.natAbs by omega)
  have h₂ := Nat.le_mul_of_pos_left b.natAbs (show 0 < c.natAbs by omega)
  omega

/-- A cheaper diagonal still respects the original entry bound, including
ties. Positivity makes the improvement in the offending row strict. -/
theorem cheaper_sum (hh : ∀ i, 0 < h i)
    (hd : ∀ i j, (minor u v i j).natAbs ≤ D)
    (hc : ∀ i, (u i).natAbs ≤ D ∧ (v i).natAbs ≤ D)
    (hle : cost h (u + v) ≤ cost h (u - v)) (i : Fin 4) :
    (u i + v i).natAbs ≤ D := by
  by_contra! hbig
  have hi := hc i
  have each (j) := Nat.mul_le_mul_right (h j) (row hi.1 hi.2 hbig (hd i j))
  have hlt := Nat.mul_lt_mul_of_pos_right
    (show (u i - v i).natAbs < (u i + v i).natAbs by omega) (hh i)
  simp only [cost, Pi.add_apply, Pi.sub_apply] at hle
  fin_cases i <;> linarith! only [each 0, each 1, each 2, each 3, hle, hlt]

private lemma axial_entries (hh : ∀ i, 0 < h i) (hx : s.x = 0)
    (hd : ∀ i j, (minor s.u s.v i j).natAbs ≤ D)
    (hc : ∀ i, (s.u i).natAbs ≤ D ∧ (s.v i).natAbs ≤ D) (i : Fin 4) :
    ((repair h s).u i).natAbs ≤ D ∧ ((repair h s).v i).natAbs ≤ D := by
  have he : repair h s =
      if cost h (s.u + s.v) ≤ cost h (s.u - s.v) then s.shift 1 else s.shift (-1) := by
    rw [repair, if_pos hx]
    rfl
  rw [he]
  split
  · rename_i hle
    exact ⟨(hc i).1, by simpa [Terms.shift, combine] using cheaper_sum hh hd hc hle i⟩
  · rename_i hlt
    have hd' (j k) : (minor s.u (-s.v) j k).natAbs ≤ D := by
      rw [show minor s.u (-s.v) j k = -minor s.u s.v j k by
        simp only [minor, Pi.neg_apply]; ring, Int.natAbs_neg]
      exact hd j k
    have hc' (j) : (s.u j).natAbs ≤ D ∧ ((-s.v) j).natAbs ≤ D := by simpa using hc j
    have hle : cost h (s.u + -s.v) ≤ cost h (s.u - -s.v) := by
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      exact le_of_not_ge hlt
    refine ⟨(hc i).1, ?_⟩
    have hbound := cheaper_sum hh hd' hc' hle i
    change (-(1 : ℤ) * s.u i + 1 * s.v i).natAbs ≤ D
    rw [show -(1 : ℤ) * s.u i + 1 * s.v i = -(s.u i + (-s.v) i) by
      rw [Pi.neg_apply]; ring, Int.natAbs_neg]
    exact hbound

theorem repair_columns (red : Reduced h s.u s.v) (hh : ∀ i, 0 < h i) (hu : s.u ≠ 0)
    (hd : ∀ i j, i < j → (minor s.u s.v i j).natAbs ≤ D) (i : Fin 4) :
    ((repair h s).u i).natAbs ≤ D ∧ ((repair h s).v i).natAbs ≤ D := by
  have hc := columns red hh hu hd
  by_cases hx : s.x = 0
  · exact axial_entries hh hx (ordered hd) hc i
  by_cases hy : s.y = 0
  · have he : repair h s = repair h s.swap := by simp [repair, hx, hy, Terms.swap]
    rw [he]
    apply axial_entries hh hy _ (fun j => (hc j).symm)
    intro j k
    rw [show minor s.swap.u s.swap.v j k = minor s.u s.v k j by
      simp only [minor, Terms.swap]; ring]
    exact ordered hd k j
  rw [repair_fixed hx hy]
  exact hc i

structure Bounds (s : Terms) (B D : ℕ) : Prop where
  nonzero : s.x ≠ 0 ∧ s.y ≠ 0
  exponents : max s.x.natAbs s.y.natAbs ≤ B
  relation : ∀ i, (s.relation i).natAbs ≤ B
  entries : ∀ i, (s.u i).natAbs ≤ D ∧ (s.v i).natAbs ≤ D
  reconstruction : ∀ i, (s.x * s.u i).natAbs ≤ B * D ∧ (s.y * s.v i).natAbs ≤ B * D
  cross : ∀ i j, (s.u i * s.v j).natAbs ≤ D ^ 2
  minors : ∀ i j, (minor s.u s.v i j).natAbs ≤ D

/-- Bound both inputs and both individual products before relying on
the small reconstructed sum or minor difference. -/
theorem repair_bounds (red : Reduced h s.u s.v) (hh : ∀ i, 0 < h i) (hu : s.u ≠ 0)
    (hd : ∀ i j, i < j → (minor s.u s.v i j).natAbs ≤ D)
    (hg : Int.gcd s.x s.y = 1) (hb : supNorm s.relation ≤ B) :
    Bounds (repair h s) B D := by
  obtain ⟨r, hx, hy⟩ := repair_spec (h := h) hg
  have hc := repair_columns red hh hu hd
  have he := (repair_max h s).trans_le ((red.coefficient_le_supNorm hh hu s.x s.y).trans hb)
  refine ⟨⟨hx, hy⟩, he, ?_, hc, ?_, ?_, ?_⟩
  · intro i
    rw [r.relation]
    exact (Finset.le_sup (f := fun j => (s.relation j).natAbs) (Finset.mem_univ i)).trans hb
  · intro i
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul (max_le_iff.mp he).1 (hc i).1,
      Nat.mul_le_mul (max_le_iff.mp he).2 (hc i).2⟩
  · intro i j
    rw [Int.natAbs_mul, sq]
    exact Nat.mul_le_mul (hc i).1 (hc j).2
  · intro i j
    exact (r.minor_abs i j).trans_le (ordered hd i j)

/-- All signed inputs and arithmetic for reconstruction and minor checks. -/
structure Signed (s : Terms) : Prop where
  exponents : fits s.x ∧ fits s.y
  relation : ∀ i, fits (s.relation i)
  entries : ∀ i, fits (s.u i) ∧ fits (s.v i)
  reconstruction : ∀ i, fits (s.x * s.u i) ∧ fits (s.y * s.v i)
  cross : ∀ i j, fits (s.u i * s.v j)
  minors : ∀ i j, fits (minor s.u s.v i j)

private lemma fits_of_le {x : ℤ} {n : ℕ} (hx : x.natAbs ≤ n) (hn : n < 2 ^ 127) :
    fits x := by
  unfold fits
  omega

theorem Bounds.signed_of_limits (b : Bounds t B D) (hb : B < 2 ^ 127) (hd : D < 2 ^ 127)
    (hp : B * D < 2 ^ 127) (hc : D ^ 2 < 2 ^ 127) : Signed t := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp b.exponents
  exact ⟨⟨fits_of_le hx hb, fits_of_le hy hb⟩, fun i => fits_of_le (b.relation i) hb,
    fun i => ⟨fits_of_le (b.entries i).1 hd, fits_of_le (b.entries i).2 hd⟩,
    fun i => ⟨fits_of_le (b.reconstruction i).1 hp, fits_of_le (b.reconstruction i).2 hp⟩,
    fun i j => fits_of_le (b.cross i j) hc, fun i j => fits_of_le (b.minors i j) hd⟩

theorem Bounds.signed (b : Bounds t B D) (hb : B ≤ 10 ^ 31) (hd : D ≤ 3174000) :
    Signed t := by
  apply b.signed_of_limits (hb.trans_lt (by decide)) (hd.trans_lt (by decide))
  · exact (Nat.mul_le_mul hb hd).trans_lt (by decide)
  · rw [sq]
    exact (Nat.mul_le_mul hd hd).trans_lt (by decide)

/-- A zero weight can hide a strict increase in an entry. The sum wins
the tie even on a saturated plane with unit maximum minor. -/
theorem zero_weight :
    let h : Fin 4 → ℕ := ![0, 1, 1, 1]
    let s : Terms := ⟨![1, 0, 0, 0], ![1, 1, 0, 0], 0, 1⟩
    Reduced h s.u s.v ∧ content s.u s.v = 1 ∧
      (∀ i j, (minor s.u s.v i j).natAbs ≤ 1) ∧ ((repair h s).v 0).natAbs = 2 := by
  intro h s
  exact ⟨by constructor <;> decide, by decide, by decide, by decide⟩

end Max.Arithmetic.FourLogCapacity
