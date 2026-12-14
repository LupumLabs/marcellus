import Navier.FreeSurfaceResponse.Modal
import Navier.FreeSurfaceResponse.Enrichment

/-! Rational moments give the full physical entries, including off-diagonals.
The floating proposal matrices are not used in these definitions or proofs. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics FreeSurfaceModeFamily FreeSurfacePolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def massEntry (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) : ℝ :=
  p.physical.1.density*p.physical.1.depth * (moment (a.polynomial*b.polynomial) : ℝ) +
    p.physical.1.density/(p.waveSquare k*p.physical.1.depth) *
      (moment (a.polynomial.derivative*b.polynomial.derivative) : ℝ)

def strainEntry (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) : ℝ :=
  let c := p.waveSquare k*p.physical.1.depth^2
  4*p.physical.1.viscosity/p.physical.1.depth *
      (moment (a.polynomial.derivative*b.polynomial.derivative) : ℝ) +
    p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3) *
      ((moment (a.polynomial.derivative.derivative*b.polynomial.derivative.derivative) : ℝ) +
        c*(moment (a.polynomial.derivative.derivative*b.polynomial +
          a.polynomial*b.polynomial.derivative.derivative) : ℝ) +
        c^2*(moment (a.polynomial*b.polynomial) : ℝ))

def transverseMassEntry (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) : ℝ :=
  p.physical.1.density*p.physical.1.depth*p.waveSquare k *
    (moment (a.polynomial.derivative*b.polynomial.derivative) : ℝ)

def transverseStrainEntry (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) : ℝ :=
  p.physical.1.viscosity*p.waveSquare k/p.physical.1.depth *
      (moment (a.polynomial.derivative.derivative*b.polynomial.derivative.derivative) : ℝ) +
    p.physical.1.viscosity*p.physical.1.depth*p.waveSquare k^2 *
      (moment (a.polynomial.derivative*b.polynomial.derivative) : ℝ)

theorem massEntry_meaning (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) :
    massEntry p k a b = poloidalMass p k a.profile b.profile := by
  simp only [massEntry, poloidalMass, ClampedPolynomial.valueL2,
    ClampedPolynomial.slopeL2, polynomialL2_inner]

theorem strainEntry_meaning (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) :
    strainEntry p k a b = poloidalStrain p k a.profile b.profile := by
  simp only [strainEntry, poloidalStrain, inner_add_left, inner_add_right,
    inner_smul_right, real_inner_smul_left, ClampedPolynomial.valueL2,
    ClampedPolynomial.slopeL2, ClampedPolynomial.secondL2, polynomialL2_inner,
    FreeSurfacePolynomial.moment_add, Rat.cast_add]
  ring

theorem transverseMassEntry_meaning (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) :
    transverseMassEntry p k a b = transverseMass p k a.profile b.profile := by
  simp only [transverseMassEntry, transverseMass, ClampedPolynomial.slopeL2, polynomialL2_inner]

theorem transverseStrainEntry_meaning (p : Parameters) (k : Frequency) (a b : ClampedPolynomial) :
    transverseStrainEntry p k a b = transverseStrain p k a.profile b.profile := by
  simp only [transverseStrainEntry, transverseStrain, ClampedPolynomial.slopeL2,
    ClampedPolynomial.secondL2, polynomialL2_inner]

theorem initial_mass (p : Parameters) (k : Frequency) (i j : Fin 2) :
    massEntry p k (initialBasis i) (initialBasis j) =
      p.physical.1.density*p.physical.1.depth *
        ((!![(1/5 : ℝ), -1/30; -1/30, 1/105]) i j) +
      p.physical.1.density/(p.waveSquare k*p.physical.1.depth) *
        ((!![(4/3 : ℝ), 1/6; 1/6, 2/15]) i j) := by
  change p.physical.1.density*p.physical.1.depth*(valueMoment i j : ℝ) +
    p.physical.1.density/(p.waveSquare k*p.physical.1.depth)*(slopeMoment i j : ℝ) = _
  rw [(initial_moments i j).1, (initial_moments i j).2.1]
  fin_cases i <;> fin_cases j <;> norm_num

theorem initial_strain (p : Parameters) (k : Frequency) (i j : Fin 2) :
    strainEntry p k (initialBasis i) (initialBasis j) =
      4*p.physical.1.viscosity/p.physical.1.depth *
        ((!![(4/3 : ℝ), 1/6; 1/6, 2/15]) i j) +
      p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3) *
        ((!![(4 : ℝ), 2; 2, 4]) i j +
          (p.waveSquare k*p.physical.1.depth^2) *
            ((!![(4/3 : ℝ), 2/3; 2/3, -4/15]) i j) +
          (p.waveSquare k*p.physical.1.depth^2)^2 *
            ((!![(1/5 : ℝ), -1/30; -1/30, 1/105]) i j)) := by
  change 4*p.physical.1.viscosity/p.physical.1.depth*(slopeMoment i j : ℝ) +
    p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3) *
      ((curvatureMoment i j : ℝ)+(p.waveSquare k*p.physical.1.depth^2)*(mixedMoment i j : ℝ) +
        (p.waveSquare k*p.physical.1.depth^2)^2*(valueMoment i j : ℝ)) = _
  rw [(initial_moments i j).1, (initial_moments i j).2.1,
    (initial_moments i j).2.2.1, (initial_moments i j).2.2.2]
  fin_cases i <;> fin_cases j <;> norm_num

end
end Navier.FreeSurfaceResponse
