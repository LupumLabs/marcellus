import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Pivot

/-! # Divisibility of the actual integer interpolation determinant

The row convention here lists the total additive degree and its first
exponent. The structured determinant theorem lists transverse degree first.
The explicit row assignment respects all weights. No assumption on minors,
error terms or the rank of the chosen columns remains in the final statement.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Valuation

open scoped Padic
open Pullback Cleared Rows Character
open Max.Arithmetic CubeProjectionAndThreeLogSchedule
open Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {p s K L : ℕ} {γ c : Triple}

def row (r : Row K L) : InterpolationJetRank.Row K L :=
  ⟨⟨second r.2, by have h := degree r.2; have ht := r.2.1.isLt; omega⟩,
    ⟨⟨first r.2, by
      change first r.2 < K - second r.2
      have h := degree r.2
      have ht := r.2.1.isLt
      omega⟩, r.1⟩⟩

theorem polynomial_weight (K L : ℕ) :
    ∑ r : Row K L, PerturbedBinomialInterpolation.rowDegree (row r) =
      jetPolyDegreeSum K L := by
  rw [← degree_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact (add_comm (second r.2) (first r.2)).trans (degree r.2)

theorem structured_size (K L : ℕ) :
    Fintype.card (InterpolationJetRank.Row K L) = jetRowCount K L := by
  simp only [InterpolationJetRank.Row, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => (K - i) * L) K

theorem full_weight (K L : ℕ) :
    InterpolationDegreeWeight.weight (InterpolationJetRank.rankCount K L)
      (K * L - 1) (Fintype.card (Row K L)) = jetFullInitialSum K L := by
  rw [count, ← structured_size, StructuredInterpolationDeterminant.full_weight_eq_degree_sum,
    Fintype.sum_sigma, jetFullInitialSum,
    ← Fin.sum_univ_eq_sum_range (fun a => ∑ m ∈ Finset.range ((K - a) * L), (a + m))]
  exact Finset.sum_congr rfl fun i _ =>
    Fin.sum_univ_eq_sum_range (fun m => i.val + m) ((K - i.val) * L)

/-- The gain after the row weights are subtracted. -/
def gain (K L : ℕ) : ℕ := jetFullInitialSum K L - jetPolyDegreeSum K L

theorem gain_formula (K : ℕ) (hL : 1 ≤ L) :
    12 * gain K L = L * (L - 1) * K * (K + 1) * (2 * K + 1) :=
  ((jet_degree_spectrum_closed_forms K L).2.2.1 hL).2.1

variable [Fact p.Prime]

theorem padic (hs : 0 < s) {b : Coeff p} (h : Represents s b γ)
    {u : ℤ_[p]} (hu : (c 2 : ℤ_[p]) * u = 1)
    (hV : (p : ℤ) ^ (s * (K * L - 1)) ∣ difference γ c) (e : Row K L → Index) :
    (p : ℤ_[p]) ^ (s * gain K L) ∣ ((matrix c γ e).det : ℤ_[p]) := by
  let A := Matrix.of fun r j : Row K L =>
    Pivot.monomial u c r (e j) * Pivot.base hs b u c (e j) r.1.val +
      Pivot.error hs b u c γ r (e j)
  let v := fun r : Row K L => (c 2 : ℤ_[p]) ^ r.2.1.val
  have eq : (Int.castRingHom ℤ_[p]).mapMatrix (matrix c γ e) =
      Matrix.of (fun r j => v r * A r j) := by
    ext r j
    exact Pivot.entry hs b hu γ r (e j)
  have bound := pow_dvd_padic_det K L hs (b 0) (b 1) row
    (fun j => Pivot.x u c (e j)) (fun j => Pivot.y u c (e j))
    (Matrix.of fun r j => Pivot.error hs b u c γ r (e j))
    (fun r j => Pivot.error_dvd hs h hu hV r (e j))
  rw [full_weight, polynomial_weight] at bound
  change _ ∣ (Int.castRingHom ℤ_[p]) (matrix c γ e).det
  rw [RingHom.map_det, eq, Matrix.det_mul_column]
  exact dvd_mul_of_dvd_right bound _

/-- A high congruence of the original signed product forces the full gain on
every integer determinant of this shape, with no size or rank assumptions. -/
theorem integer (hs : 0 < s) (hg : ∀ i, (p : ℤ) ^ s ∣ γ i - 1)
    (hc : ¬(p : ℤ) ∣ c 2) (hV : (p : ℤ) ^ (s * (K * L - 1)) ∣ difference γ c)
    (e : Row K L → Index) :
    (p : ℤ) ^ (s * gain K L) ∣ (matrix c γ e).det := by
  obtain ⟨b, h⟩ := represent hg
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (Power.pivot hc)
  rw [← PadicInt.pow_p_dvd_int_iff]
  exact padic hs h hu hV e

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Valuation
