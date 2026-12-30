import Max.Hypotheses.PolyMax.LocalSlice.Forms

/-! # Observations on the normalized plane

Only algebraic linearity is imposed here. Evaluations, and finite linear
combinations of evaluations, will supply these functionals in the counting
argument. An offset multiplies the observed functions by a coordinate monomial.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Polynomial Finset Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Observation := Dual ℂ (ℝ × ℝ → ℂ)

/-- A coordinate monomial. -/
def mon (a b : ℕ) (z : ℝ × ℝ) : ℂ := (z.1 : ℂ) ^ a * (z.2 : ℂ) ^ b

/-- All monomial observations. -/
def moments : Observation →ₗ[ℂ] Moments where
  toFun L a b := L (mon a b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiply the input by a fixed coordinate monomial. -/
def shift (L : Observation) (a b : ℕ) : Observation where
  toFun g := L fun z => mon a b z * g z
  map_add' f g := by simp [mul_add, ← Pi.add_def]
  map_smul' c f := by
    change L _ = c • L _
    rw [← map_smul]
    congr 1
    funext z
    simp [mul_left_comm]

theorem shift_mon (L : Observation) (a b i j : ℕ) :
    shift L a b (mon i j) = L (mon (a + i) (b + j)) := by
  change L _ = _
  congr 1
  funext z
  simp only [mon, pow_add]
  ring

theorem shift_value (L : Observation) (a b k : ℕ) (A : ℂ[X]) :
    shift L a b (fun z => value k A z.1 z.2) = pair k a b (moments L) A := by
  have eq : (fun z : ℝ × ℝ => value k A z.1 z.2) =
      ∑ i ∈ range (k + 1), A.coeff i • mon i (k - i) := by
    funext z
    simp [value_eq, Finset.sum_apply, mon]
  rw [eq, map_sum, pair_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul, shift_mon]; rfl

abbrev Series := FormalMultilinearSeries ℝ Space Space

/-- Parametrize a parallel plane with a translation of size `d` in direction `u`. -/
def planePoint (v w u : Space) (d : ℝ) (z : ℝ × ℝ) : Space :=
  z.1 • v + z.2 • w + d • u

/-- One projected homogeneous term in a Taylor expansion on the parallel plane. -/
def sample (p : Series) (n : ℕ) (v w u : Space) (d : ℝ) (b : Space) (z : ℝ × ℝ) : ℂ :=
  ↑⟪Leading.term p n (planePoint v w u d z), b⟫

end
end Max.Hypotheses.PolyMax.LocalSlice
