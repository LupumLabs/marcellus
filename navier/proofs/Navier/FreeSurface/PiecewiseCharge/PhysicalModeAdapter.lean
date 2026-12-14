import Navier.FreeSurface.PiecewiseCharge.DirectFlux
import Navier.Semantics.FreeSurfaceModeTraction

/-! The original physical parameters and k0 are retained. The scaled point is
an internal equality of energy forms, not a physical-point or PDE isometry.
-/

namespace Navier.FreeSurface.PiecewiseCharge.PhysicalModeAdapter

open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfacePhysical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceCellCertificate

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

def scaledPoint (p : Point) (k0 : ℝ) (hk0 : 0 < k0) : Point :=
  ⟨{ depth := k0*p.1.depth, density := p.1.density/k0,
     viscosity := k0*p.1.viscosity, gravity := k0*p.1.gravity,
     surfaceTension := k0^2*p.1.surfaceTension }, by
    constructor <;> dsimp <;>
      positivity [p.2.depth,p.2.density,p.2.viscosity,p.2.gravity,p.2.surfaceTension]⟩

def scales (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) : Scales where
  h := p.1.depth
  rho := p.1.density
  mu := p.1.viscosity
  q2 := k0^2*waveSquare k
  R := p.1.density*p.1.gravity+p.1.surfaceTension*(k0^2*waveSquare k)
  h_pos := p.2.depth
  rho_pos := p.2.density
  mu_pos := p.2.viscosity
  q2_pos := mul_pos (sq_pos_of_pos hk0) (waveSquare_pos k)
  R_pos := by positivity [p.2.density,p.2.gravity,p.2.surfaceTension,waveSquare_pos k]

def q (k0 : ℝ) (k : Frequency) : ℝ := k0*waveNumber k

theorem q_pos (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) : 0 < q k0 k :=
  mul_pos hk0 (waveNumber_pos k)

theorem q_square (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) :
    (q k0 k)^2 = (scales p k0 hk0 k).q2 := by
  simp [q,scales,mul_pow,waveNumber_sq]

theorem relative_square (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) :
    (waveNumber k*(scaledPoint p k0 hk0).1.depth)^2 = (scales p k0 hk0 k).Q := by
  simp only [scaledPoint,scales,Scales.Q,mul_pow,waveNumber_sq]
  ring

theorem restoring (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) :
    restoringWeight (scaledPoint p k0 hk0) k = (scales p k0 hk0 k).R := by
  unfold restoringWeight scaledPoint scales
  dsimp
  rw [waveNumber_sq]
  field_simp

def data (k0 : ℝ) (k : Frequency) (c d : L2) : Data :=
  WithLp.toLp 2 ![c,q k0 k • d]

theorem strain_norm (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (c d : L2) :
    ‖strainCoordinates (scaledPoint p k0 hk0) k (data k0 k c d)‖^2 =
      poloidalDissipation (scales p k0 hk0 k) c +
        transverseDissipation (scales p k0 hk0 k) d := by
  rw [strainCoordinates_norm,strainMap_norm_sq]
  simp only [data,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have relative := relative_square p k0 hk0 k
  rw [mul_pow] at relative
  rw [relative]
  simp only [poloidalDissipation,transverseDissipation,scaledPoint,scales,
    Scales.Q,q,mul_pow,waveNumber_sq]
  field_simp [ne_of_gt hk0,ne_of_gt p.2.depth,ne_of_gt (waveSquare_pos k)]
  ring

theorem mass_norm (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (v b : L2) :
    ‖massCoordinates (scaledPoint p k0 hk0) k (data k0 k v b)‖^2 =
      (scales p k0 hk0 k).rho*(scales p k0 hk0 k).h *
        (‖K v‖^2+‖v‖^2/(scales p k0 hk0 k).Q+
          (scales p k0 hk0 k).q2*‖b‖^2) := by
  rw [massCoordinates_norm,massMap_norm_sq]
  simp only [data,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [scaledPoint,scales,Scales.Q,q,mul_pow,waveNumber_sq]
  field_simp [ne_of_gt hk0,ne_of_gt p.2.depth,ne_of_gt (waveSquare_pos k)]

theorem mass_pair (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (v b x y : L2) :
    inner ℝ (massCoordinates (scaledPoint p k0 hk0) k (data k0 k v b))
      (massCoordinates (scaledPoint p k0 hk0) k (data k0 k x y)) =
      (scales p k0 hk0 k).rho*(scales p k0 hk0 k).h *
        (inner ℝ (K v) (K x)+inner ℝ v x/(scales p k0 hk0 k).Q+
          (scales p k0 hk0 k).q2*inner ℝ b y) := by
  change inner ℝ (massMap _ _ _) (massMap _ _ _) = _
  rw [massMap_inner]
  simp only [data,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    real_inner_smul_left,inner_smul_right,scaledPoint,scales,Scales.Q,q,
    waveNumber_sq]
  field_simp [ne_of_gt hk0,ne_of_gt p.2.depth,ne_of_gt (waveNumber_pos k)]
  simp only [waveNumber_sq]

theorem strain_pair (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    (c d x y : L2) :
    inner ℝ (strainCoordinates (scaledPoint p k0 hk0) k (data k0 k c d))
      (strainCoordinates (scaledPoint p k0 hk0) k (data k0 k x y)) =
      (scales p k0 hk0 k).mu/(scales p k0 hk0 k).h *
        (4*inner ℝ (K c) (K x)+
          inner ℝ (c+(scales p k0 hk0 k).Q • K (K c))
            (x+(scales p k0 hk0 k).Q • K (K x))/(scales p k0 hk0 k).Q+
          (scales p k0 hk0 k).q2*
            (inner ℝ d y+(scales p k0 hk0 k).Q*inner ℝ (K d) (K y))) := by
  change inner ℝ (strainMap _ _ _) (strainMap _ _ _) = _
  rw [strainMap_inner]
  simp only [data,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    real_inner_smul_left,inner_smul_right,map_smul]
  rw [relative_square]
  simp only [scaledPoint,scales,Scales.Q,q,waveNumber_sq,mul_pow]
  field_simp [ne_of_gt hk0,ne_of_gt p.2.depth,ne_of_gt (waveSquare_pos k)]
  simp only [waveNumber_sq]
  ring

theorem phaseTurn_adjoint (a b : PhaseVector) :
    inner ℝ a (phaseTurn b) = inner ℝ (-phaseTurn a) b := by
  simp [phaseTurn_apply,PiLp.inner_apply,Fin.sum_univ_two]

/-- These are the actual Cartesian work coefficients, with no phase half. -/
def longitudinalWork (h q2 kx ky : ℝ) (tx ty : PhaseVector) : PhaseVector :=
  -(h*q2)⁻¹ • phaseTurn (kx • tx+ky • ty)

def transverseWork (kx ky : ℝ) (tx ty : PhaseVector) : PhaseVector :=
  -ky • tx+kx • ty

theorem longitudinalWork_phases (h q2 kx ky : ℝ) (tx ty : PhaseVector) :
    longitudinalWork h q2 kx ky tx ty = WithLp.toLp 2
      ![-(kx*tx 1+ky*ty 1)/(q2*h), (kx*tx 0+ky*ty 0)/(q2*h)] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [longitudinalWork,phaseTurn_apply,div_eq_mul_inv] <;> ring

theorem cartesian_work (h q kx ky : ℝ) (hq : q ≠ 0)
    (tx ty v b : PhaseVector) :
    inner ℝ (q⁻¹ • (kx • tx+ky • ty)) (phaseTurn ((q*h)⁻¹ • v)) +
      inner ℝ (q⁻¹ • transverseWork kx ky tx ty) (q • b) =
        inner ℝ (longitudinalWork h (q^2) kx ky tx ty) v +
          inner ℝ (transverseWork kx ky tx ty) b := by
  rw [phaseTurn_adjoint]
  simp only [longitudinalWork,map_smul,neg_smul,real_inner_smul_left,
    inner_smul_right,inner_neg_left]
  field_simp

end
end Navier.FreeSurface.PiecewiseCharge.PhysicalModeAdapter
