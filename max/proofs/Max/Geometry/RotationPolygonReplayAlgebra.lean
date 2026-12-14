import Max.BackwardEuler.AttenuatedPolygonCertificate

/-! Rational interpretation of the integer identities checked during polygon replay. -/

namespace Max.RotationPolygonReplay

open AttenuatedPolygonCertificate (ExactRow InDisk Vertex anchor damping)

set_option autoImplicit false

def signedMagnitude (negative : Bool) (magnitude : ℕ) : ℤ :=
  if negative then -(magnitude : ℤ) else magnitude

@[simp] theorem signedMagnitude_zero (negative : Bool) : signedMagnitude negative 0 = 0 := by
  cases negative <;> rfl

def rationalVertex (x y : ℤ) (denominator : ℕ) : Vertex :=
  ((x : ℚ) / denominator, (y : ℚ) / denominator)

private theorem signedMagnitude_sq (negative : Bool) (n : ℕ) :
    (signedMagnitude negative n : ℚ) ^ 2 = (n : ℚ) ^ 2 := by
  cases negative <;> simp [signedMagnitude]

theorem disk_of_cross (negativeX negativeY : Bool) {x y d : ℕ} (hd : 0 < d)
    (h : 16 * (x ^ 2 + y ^ 2) ≤ d ^ 2) :
    InDisk (rationalVertex (signedMagnitude negativeX x) (signedMagnitude negativeY y) d) := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h' : 16 * ((x : ℚ) ^ 2 + (y : ℚ) ^ 2) ≤ (d : ℚ) ^ 2 := by exact_mod_cast h
  simp only [InDisk, rationalVertex, div_pow, signedMagnitude_sq, ← add_div]
  apply (div_le_iff₀ (sq_pos_of_pos hd')).2
  norm_num
  linarith only [h']

theorem anchor_of_cross (negativeY : Bool) {x y d : ℕ} (hd : 0 < d)
    (hx : 4 * x = d) (hy : y = 0) :
    rationalVertex (signedMagnitude false x) (signedMagnitude negativeY y) d = anchor := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hy, signedMagnitude_zero]
  simp [rationalVertex, signedMagnitude, anchor]
  apply (div_eq_iff hd').2
  have hx' : (4 : ℚ) * x = d := by exact_mod_cast hx
  linarith only [hx']

/-- The signed numerator represented by two unsigned accumulators. -/
def railValue (positive negative : ℕ) : ℚ := (positive : ℚ) - (negative : ℚ)

/-- Add one weighted coordinate, using the previous denominator to scale its numerator. -/
theorem update_affine (accumulator coordinate : ℚ) (D d w : ℕ) (hD : 0 < D) (hd : 0 < d) :
    (accumulator * (d : ℚ) + (D : ℚ) * (w : ℚ) * coordinate) / (↑(D * d) : ℚ) =
      accumulator / D + (w : ℚ) * (coordinate / d) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

/-- Interpret the final cross-product check as one damped coordinate identity. -/
theorem affine_of_cross {b d D W : ℕ} {accumulator source : ℚ}
    (hd : 0 < d) (hD : 0 < D) (hW : 0 < W)
    (h : 5 * (2 : ℚ) ^ b * (d : ℚ) * accumulator =
      ((2 : ℚ) ^ b - 1) * (D : ℚ) * (W : ℚ) * source) :
    accumulator / D / W = damping b * (source / d) / 5 := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hW' : (W : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
  unfold damping
  field_simp
  linear_combination h

private theorem sum_div {α : Type} (terms : List α) (f : α → ℚ) (d : ℚ) :
    (terms.map fun t => f t / d).sum = (terms.map f).sum / d := by
  induction terms with
  | nil => simp
  | cons t terms ih => simp [ih, add_div]

/-- Normalize the row's weighted sums by its shared, positive weight denominator. -/
theorem exact_row_of_totals {vertices : Array Vertex} {target : Vertex} {terms : List (ℕ × Vertex)}
    {W : ℕ} (hW : 0 < W) (hv : ∀ t ∈ terms, t.2 ∈ vertices)
    (hw : (terms.map Prod.fst).sum = W)
    (hx : (terms.map (fun t => (t.1 : ℚ) * t.2.1)).sum / W = target.1)
    (hy : (terms.map (fun t => (t.1 : ℚ) * t.2.2)).sum / W = target.2) :
    ExactRow vertices target (terms.map fun t => ((t.1 : ℚ) / W, t.2)) := by
  have hW' : (0 : ℚ) < W := by exact_mod_cast hW
  have hw' : (terms.map fun t => (t.1 : ℚ)).sum = (W : ℚ) := by
    simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def] using
      congrArg (fun n : ℕ => (n : ℚ)) hw
  constructor
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hv s hs
  · intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    exact div_nonneg (Nat.cast_nonneg _) hW'.le
  · simp only [List.map_map, Function.comp_def]
    rw [sum_div, hw', div_self hW'.ne']
  · simpa only [List.map_map, Function.comp_def, div_mul_eq_mul_div, sum_div] using hx
  · simpa only [List.map_map, Function.comp_def, div_mul_eq_mul_div, sum_div] using hy

end Max.RotationPolygonReplay
