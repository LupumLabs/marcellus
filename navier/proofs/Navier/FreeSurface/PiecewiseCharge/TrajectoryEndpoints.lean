import Navier.FreeSurface.PiecewiseCharge.ModalCandidate

/-! Exact stored-frame contact of the reconstructed reference. -/

namespace Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints

open Polynomial Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceCellCertificate
open TensorCell PhysicalModeAdapter ModalCandidate

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem derivativePieces_add (p q : Pieces) :
    derivativePieces (p+q)=derivativePieces p+derivativePieces q := by
  funext e
  simp only [derivativePieces,Pi.add_apply,map_add,mul_add]

def curvature (a : Primal) : L2 := denote (derivativePieces (primalLocal a))

theorem curvature_add (a b : Primal) : curvature (a+b)=curvature a+curvature b := by
  simp only [curvature,primalLocal_add,derivativePieces_add,denote_add]

theorem curvature_smul (r : ℚ) (a : Primal) : curvature (r • a)=(r : ℝ) • curvature a := by
  simp only [curvature,primalLocal_smul,derivativePieces_smul,denote_smul]

theorem curvature_sub (a b : Primal) : curvature (a-b)=curvature a-curvature b := by
  have h : a-b=a+(-1 : ℚ) • b := by module
  rw [h,curvature_add,curvature_smul]
  simp [sub_eq_add_neg]

theorem curvature_interpolate (a : Fin 3 → Primal) :
    (fun i => curvature (interpolate (a 0) (a 1) (a 2) i))=
      realInterpolate (curvature (a 0)) (curvature (a 1)) (curvature (a 2)) := by
  funext i
  fin_cases i
  · rfl
  · change curvature ((-4 : ℚ) • a 0+(9/2 : ℚ) • a 1-(1/2 : ℚ) • a 2)=_
    simp only [curvature_sub,curvature_add,curvature_smul]
    norm_num [realInterpolate]
  · change curvature ((3 : ℚ) • a 0-(9/2 : ℚ) • a 1+(3/2 : ℚ) • a 2)=_
    simp only [curvature_sub,curvature_add,curvature_smul]
    norm_num [realInterpolate]

theorem c_interpolates (b : BlockData) :
    b.c=realInterpolate (curvature (b.v 0)) (curvature (b.v 1)) (curvature (b.v 2)) :=
  curvature_interpolate b.v

theorem d_interpolates (b : BlockData) :
    b.d=realInterpolate (curvature (b.B 0)) (curvature (b.B 1)) (curvature (b.B 2)) :=
  curvature_interpolate b.B

theorem eta_interpolates (a : Fin 3 → ℚ) :
    (fun i => (scalarPowers a i : ℝ))=realInterpolate (a 0 : ℝ) (a 1 : ℝ) (a 2 : ℝ) := by
  funext i
  fin_cases i <;> simp [scalarPowers,interpolate,realInterpolate]

def snapshotForm (c : CellData) (hc : c.Valid) (m : Fin 3) (s : StateValues) :
    W (point c hc) (frequency m) :=
  encodeForm _ _
    (WithLp.toLp 2 (fun p => strainCoordinates (point c hc) (frequency m)
      (data (c.parameters 5) (frequency m) (curvature (s.poloidal m p))
        (curvature (s.transverse m p)))))
    (WithLp.toLp 2 (fun p => (s.height m p : ℝ)))

def snapshot (c : CellData) (hc : c.Valid) (m : Fin 3) (s : StateValues) :
    X (point c hc) (frequency m) := stateInclusion _ _ (snapshotForm c hc m s)

theorem physical_form_ext (p : Point) (k : Frequency) {x y : W p k}
    (hv : formVelocity p k x=formVelocity p k y)
    (hh : formPhysicalHeight p k x=formPhysicalHeight p k y) : x=y := by
  calc
    x=encodeForm p k (formVelocity p k x) (formPhysicalHeight p k x) := (encodeForm_decode p k x).symm
    _=encodeForm p k (formVelocity p k y) (formPhysicalHeight p k y) := by rw [hv,hh]
    _=y := encodeForm_decode p k y

theorem form_at_start (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    form c hc m start start=snapshotForm c hc m (c.states 0) := by
  simp only [form,sub_self,zero_div,powerValue,zero_smul,zero_pow (by decide : 2≠0),
    add_zero,coefficient,velocityCoefficient,heightCoefficient,scalarPowers,
    BlockData.c,BlockData.d,BlockData.V,BlockData.rotation,primalPowers,interpolate,
    Matrix.cons_val_zero,CellData.block,snapshotForm,curvature]

theorem form_at_end (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    form c hc m start (start+(c.duration : ℝ))=snapshotForm c hc m (c.states 2) := by
  apply physical_form_ext
  · apply PiLp.ext
    intro p
    rw [velocity_form]
    simp only [snapshotForm,encodeForm_velocity]
    rw [show (start+(c.duration : ℝ)-start)/(c.duration : ℝ)=1 by
      field_simp [ne_of_gt (by exact_mod_cast hc.2 : (0 : ℝ)<c.duration)]; ring]
    rw [c_interpolates,d_interpolates,interpolation_one,interpolation_one]
    rfl
  · apply PiLp.ext
    intro p
    rw [height_form]
    simp only [snapshotForm,encodeForm_physicalHeight]
    rw [show (start+(c.duration : ℝ)-start)/(c.duration : ℝ)=1 by
      field_simp [ne_of_gt (by exact_mod_cast hc.2 : (0 : ℝ)<c.duration)]; ring]
    rw [scalarCurve,eta_interpolates,interpolation_one]
    rfl

theorem state_at_start (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    state c hc m start start=snapshot c hc m (c.states 0) := by
  rw [state,form_at_start]
  rfl

theorem state_at_end (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    state c hc m start (start+(c.duration : ℝ))=snapshot c hc m (c.states 2) := by
  rw [state,form_at_end]
  rfl

end
end Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints
