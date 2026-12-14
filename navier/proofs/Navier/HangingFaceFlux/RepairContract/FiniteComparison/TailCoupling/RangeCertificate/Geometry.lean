import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Legendre

/-! Compact Legendre slots on the original five physical squares. The field has a single
coarse polynomial in each component, evaluated in the measured broken L² space. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix MeasureTheory RectangularSweep
open RectangularSweep.Reflection (square)
open RectangularSweep.RT0Weak (weakKernel)

/-- A first component has degrees `(k+1,k)` and a second component has degrees `(k,k+1)`. -/
abbrev Component (k : ℕ) :=
  (Fin (k + 2) × Fin (k + 1)) ⊕ (Fin (k + 1) × Fin (k + 2))

/-- Cell indices in this type follow the existing geometric sweep. -/
abbrev Slot (k : ℕ) := Cell × Component k

/-- Packet order is C0, K00, K10, K01, K11. The physical sweep visits K11 before K01. -/
def packetCellToSweep : Fin 5 ≃ Cell := Equiv.swap 3 4

theorem packetCellToSweep_table : (packetCellToSweep : Fin 5 → Cell) = ![0, 1, 2, 4, 3] := by
  funext c
  fin_cases c <;> decide

/-- The west faces of packet cells K00 and K01 parameterize respectively the lower and upper
halves of the same east face of C0. The identities hold for the entire tangential coordinate. -/
theorem packet_hanging_half_coordinates (t : ℝ) :
    let coarse := square (packetCellToSweep 0)
    let lower := square (packetCellToSweep 1)
    let upper := square (packetCellToSweep 3)
    coarse.right = lower.left ∧ coarse.right = upper.left ∧
      lower.bottom + lower.side * t = coarse.bottom + coarse.side * (t / 2) ∧
      upper.bottom + upper.side * t = coarse.bottom + coarse.side * ((1 + t) / 2) := by
  change 0 + 1 = (1 : ℝ) ∧ 0 + 1 = (1 : ℝ) ∧
    0 + (1 / 2) * t = 0 + 1 * (t / 2) ∧
    1 / 2 + (1 / 2) * t = 0 + 1 * ((1 + t) / 2)
  exact ⟨by norm_num, by norm_num, by ring, by ring⟩

def degrees {k : ℕ} : Component k → ℕ × ℕ
  | .inl (i, j) => (i, j)
  | .inr (i, j) => (i, j)

/-- The coarse square contributes unit area and each fine square contributes one quarter. -/
def slotMass {k : ℕ} (s : Slot k) : ℚ :=
  (if s.1 = 0 then 1 else 1 / 4) /
    ((2 * (degrees s.2).1 + 1 : ℚ) * (2 * (degrees s.2).2 + 1 : ℚ))

theorem slotMass_pos {k : ℕ} (s : Slot k) : 0 < slotMass s := by
  unfold slotMass
  split <;> positivity

abbrev PatchField := Broken Reflection.V

noncomputable section

/-- Mathlib's shifted polynomial at `1-x` is the packet's `Pₙ(2x-1)` on the unit interval. -/
def mode (n : ℕ) (x : ℝ) : ℝ :=
  ((PhysicalRTk.legendre n).map (algebraMap ℚ ℝ)).eval (1 - x)

private theorem continuous_mode (n : ℕ) : Continuous (mode n) :=
  ((PhysicalRTk.legendre n).map (algebraMap ℚ ℝ)).continuous.comp
    (continuous_const.sub continuous_id)

def componentAxis {k : ℕ} : Component k → ℂ
  | .inl _ => 1
  | .inr _ => Complex.I

def cellMode {k : ℕ} (c : Cell) (d : Component k) (z : ℂ) : ℂ :=
  (mode (degrees d).1 ((z.re - (square c).left) / (square c).side) *
   mode (degrees d).2 ((z.im - (square c).bottom) / (square c).side)) •
    componentAxis d

private theorem continuous_cellMode {k : ℕ} (c : Cell) (d : Component k) :
    Continuous (cellMode c d) := by
  unfold cellMode
  apply Continuous.smul _ continuous_const
  apply Continuous.mul
  · exact (continuous_mode _).comp ((Complex.continuous_re.sub continuous_const).div_const _)
  · exact (continuous_mode _).comp ((Complex.continuous_im.sub continuous_const).div_const _)

private theorem memLp_cellMode {k : ℕ} (c : Cell) (d : Component k) :
    MemLp (cellMode c d) 2 (volume.restrict (square c).cell) :=
  (memLp_two_iff_integrable_sq_norm (continuous_cellMode c d).aestronglyMeasurable).2
    ((square c).integrable_cell ((continuous_cellMode c d).norm.pow 2).continuousOn)

/-- Each Legendre tensor mode is supported on one original cell and one vector component. -/
def basisField {k : ℕ} (s : Slot k) : PatchField :=
  WithLp.toLp 2 fun c => if c = s.1 then (memLp_cellMode c s.2).toLp _ else 0

theorem basisField_off_cell {k : ℕ} (s : Slot k) {c : Cell} (hc : c ≠ s.1) :
    basisField s c = 0 := by simp [basisField, hc]

theorem basisField_on_cell {k : ℕ} (s : Slot k) :
    (basisField s s.1 : ℂ → ℂ) =ᵐ[volume.restrict (square s.1).cell] cellMode s.1 s.2 := by
  simpa [basisField] using (memLp_cellMode s.1 s.2).coeFn_toLp

def evaluate (k : ℕ) : (Slot k → ℝ) →ₗ[ℝ] PatchField :=
  Fintype.linearCombination ℝ basisField

/-- The native space consists of order-`k` fields in the physical weak homogeneous flux kernel. -/
abbrev nativeSpace (k : ℕ) : Submodule ℝ PatchField := (evaluate k).range ⊓ weakKernel

instance (k : ℕ) : (nativeSpace k).HasOrthogonalProjection := by
  letI : FiniteDimensional ℝ (evaluate k).range := LinearMap.finiteDimensional_range _
  letI : FiniteDimensional ℝ (nativeSpace k) := Submodule.finiteDimensional_inf_left _ _
  letI := FiniteDimensional.complete ℝ (nativeSpace k)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

abbrev nativeQuotient (k : ℕ) : Submodule ℝ PatchField :=
  (evaluate k).range ⊓ (nativeSpace k)ᗮ

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
