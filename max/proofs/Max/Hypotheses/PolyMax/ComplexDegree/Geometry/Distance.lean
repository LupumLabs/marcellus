import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Basic

/-! # Invertibility of the squared-distance matrix on independent sets -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {f : Fin n → ℝ}

/-- The real squared-distance matrix acts on weights restricted to the selected labels. -/
def distRow (p : Fin n → Space) (s : Finset (Fin n)) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ s, f k * sep p k i

private theorem row_shift (p : Fin n → Space) (s : Finset (Fin n)) (f : Fin n → ℝ)
    (i : Fin n) :
    distRow p s f i =
      (∑ k ∈ s, f k * ‖p k‖^2) - 2 * ⟪∑ k ∈ s, f k • p k, p i⟫ +
        (∑ k ∈ s, f k) * ‖p i‖^2 := by
  rw [sum_inner, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [sep, norm_sub_sq_real, real_inner_smul_left]
  ring

/-- On weights with zero total the squared-distance form is negative
definite, since it is minus twice the squared norm of the moment. -/
theorem General.energy (gp : General p) (hs : s.card ≤ 4)
    (total : ∑ i ∈ s, f i = 0) (row : ∑ i ∈ s, f i * distRow p s f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  let v := ∑ k ∈ s, f k • p k
  let C := ∑ k ∈ s, f k * ‖p k‖^2
  have h : 2 * ⟪v,v⟫ = (∑ i ∈ s, f i) * C - ∑ i ∈ s, f i * distRow p s f i := by
    change 2 * ⟪v, ∑ k ∈ s, f k • p k⟫ = _
    rw [inner_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_smul_right, row_shift, total, zero_mul, add_zero]
    change 2 * (f k * ⟪v,p k⟫) = f k * C - f k * (C - 2 * ⟪v,p k⟫)
    ring
  rw [real_inner_self_eq_norm_sq, total, zero_mul, row, sub_zero] at h
  exact gp.free hs total (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h).resolve_left two_ne_zero)))

theorem General.constant (gp : General p) (hs : s.card ≤ 4)
    (total : ∑ i ∈ s, f i = 0) {r : ℝ} (row : ∀ i ∈ s, distRow p s f i = r) :
    ∀ i ∈ s, f i = 0 := by
  apply gp.energy hs total
  calc
    _ = (∑ i ∈ s, f i) * r := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [row i hi]
    _ = 0 := by rw [total, zero_mul]

private theorem subtract_one (p : Fin n → Space) (s : Finset (Fin n)) (f : Fin n → ℝ)
    {i : Fin n} (hi : i ∈ s) (k : Fin n) (a : ℝ) :
    distRow p s (fun j => f j - if j = i then a else 0) k =
      distRow p s f k - a * sep p i k := by
  simp [distRow, sub_mul, Finset.sum_sub_distrib, ite_mul, hi]

/-- A kernel vector corrected at a single index has zero total. Its
distance energy still vanishes since the diagonal is zero. -/
theorem General.kernel (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 4)
    (row : ∀ i ∈ s, distRow p s f i = 0) : ∀ i ∈ s, f i = 0 := by
  obtain ⟨i,k,hi,hk,ne⟩ := Finset.one_lt_card_iff.mp lo
  let a := ∑ j ∈ s, f j
  let g (j : Fin n) := f j - if j = i then a else 0
  have total : ∑ j ∈ s, g j = 0 := by simp [g, Finset.sum_sub_distrib, hi, a]
  have shifted (j : Fin n) (hj : j ∈ s) : distRow p s g j = -a * sep p i j := by
    rw [show distRow p s g j = _ from subtract_one p s f hi j a, row j hj]
    ring
  have energy : ∑ j ∈ s, g j * distRow p s g j = 0 := by
    calc
      _ = -a * distRow p s g i := by
        rw [distRow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [shifted j hj, sep_comm p i j]; ring
      _ = 0 := by rw [shifted i hi, sep_self, mul_zero, mul_zero]
  have ker := gp.energy hs total energy
  have zero : distRow p s g k = 0 := Finset.sum_eq_zero fun j hj => by rw [ker j hj, zero_mul]
  rw [shifted k hk] at zero
  have za : a = 0 := neg_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (gp.sep_ne ne))
  exact gp.constant hs za row

end
end Max.Hypotheses.PolyMax.ComplexDegree
