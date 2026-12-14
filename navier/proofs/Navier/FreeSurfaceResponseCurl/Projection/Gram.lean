import Navier.FreeSurfaceResponseCurl.Projection.Operands
import Navier.FreeSurfaceResponseCurl.Transport.BalanceIntegral

/-! Kinetic pairing on the periodic slab and exact polynomial Gram matrices. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open FreeSurfaceResponseDetail (Sector)
open Stretching Transport
open scoped BigOperators Interval RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The velocity part of the kinetic metric. A constant positive density and
the slab thickness multiply both sides of the projection equations. -/
def kineticPair (p : Parameters) (u v : SlabVelocity) : ℝ :=
  columnMean p (fun z x => ∑ i, u z x i * v z x i)

theorem columnMean_unitDepth (p : Parameters) (f : SlabScalar) :
    columnMean p f = ∫ r in (0 : ℝ)..1,
      normalizedMean p (f (p.physical.1.depth * r - p.physical.1.depth)) := by
  exact (CellPolynomial.normalizedDepthIntegral_eq_physical
    (fun z => normalizedMean p (f z)) p.physical.2.depth).symm

theorem physicalHeight_mean_pair (p : Parameters) (a b : Fin 3 → PhaseVector) :
    normalizedMean p (fun x => physicalHeight p a x * physicalHeight p b x) =
      ∑ m, ∑ ph, a m ph * b m ph := by
  simp only [normalizedMean, physicalHeight, smul_smul,
    mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
  rw [bandHeight_inner]
  simp [PiLp.inner_apply, mul_comm]

def modalPairMoment (a b : Modal) : ℚ :=
  moment (∑ i, ∑ m, ∑ ph, a m i ph * b m i ph)

/-- Parseval's formula in the two real phases, followed by exact unit-depth moments. -/
theorem physical_modal_pair_moment (p : Parameters) (a b : Modal) :
    kineticPair p
      (fun z x i => physicalHeight p (fun m => evaluateModal a (depthCoordinate p z) m i) x)
      (fun z x i => physicalHeight p (fun m => evaluateModal b (depthCoordinate p z) m i) x) =
      (modalPairMoment a b : ℝ) := by
  rw [kineticPair, columnMean_unitDepth, modalPairMoment, ← FreeSurfacePolynomial.integral_eval]
  congr 1
  funext r
  simp only [depthCoordinate_at]
  rw [normalizedMean_sum]
  · simp only [physicalHeight_mean_pair, evaluateModal, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      evalQ, CellPolynomial.timeValueRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval_map]
  · intro i
    exact (physicalHeight_continuous _ _).mul (physicalHeight_continuous _ _)

/-- One entry of the active sector matrix, with `ρh` divided out. The
transverse shape is the velocity potential used by the stored response. -/
def gramEntry (h k₀ : ℚ) (s : Sector) (m : Fin 3) (i j : Fin 8) : ℚ :=
  let a := shapeQ s i
  let b := shapeQ s j
  let q := squareQ k₀ m
  match s with
  | .poloidal => moment (a * b) + moment (a.derivative * b.derivative) / (q * h ^ 2)
  | .transverse => q * moment (a * b)

def matrixApply (h k₀ : ℚ) (order : Order) (rate : Rate)
    (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) : ℚ :=
  ∑ j, gramEntry h k₀ s m i j * (if j.val < order s then rate s m ph j else 0)

end
end Navier.FreeSurfaceResponseCurl.Projection
