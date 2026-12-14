import Navier.FreeSurface.PiecewiseCharge.MomentBridge

/-! Literal integer-table square normalizers, including division before cast.
The native loop and integer-operation bridges remain in the source lane.
-/

namespace Navier.FreeSurface.PiecewiseCharge.ChartMoments

open Finset TensorMoments MomentBridge

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def timeSquare (a : Fin 3 → ℚ) : ℚ := ∑ t : Fin 3,
  ((15/(2*t.val+1) : ℕ) : ℚ)*(∑ u,(temporalTable t u : ℚ)*a u)^2

theorem time_square_normalized (a : Fin 3 → ℚ) : timeSquare a/540=scalarTimeMoment a := by
  norm_num [timeSquare,scalarTimeMoment,temporalTable,Fin.sum_univ_succ,Fin.succ,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring

def oddScale : ℕ := 218243025
def spatialNorm : ℚ := 6126120^2*36*(oddScale : ℚ)
def normDenominator : ℚ := 2^32*spatialNorm

def nativeTransform (a : Index → ℚ) (k : Index) : ℚ :=
  ∑ i,(temporalTable k.1 i.1 : ℚ)*(spatialTable k.2 i.2 : ℚ)*a i

def nativeSquare (a : Index → ℚ) : ℚ := ∑ k : Index,
  ((oddScale/((2*k.1.val+1)*(2*k.2.val+1)) : ℕ) : ℚ)*(nativeTransform a k)^2

theorem native_transform (a : Index → ℚ) (k : Index) :
    nativeTransform a k=(6*6126120)*transformed a k := by
  simp only [nativeTransform,transformed,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [tensorMap,timeMap,spaceMap]
  ring

theorem odd_weight (k : Index) :
    ((oddScale/((2*k.1.val+1)*(2*k.2.val+1)) : ℕ) : ℚ)=
      (oddScale : ℚ)/diagonalDenominator k := by
  obtain ⟨t,s⟩ := k
  fin_cases t <;> fin_cases s <;> norm_num [oddScale,diagonalDenominator]

theorem native_square_normalized (a : Index → ℚ) : nativeSquare a/spatialNorm=diagonalSquare a := by
  simp only [nativeSquare,sum_div,diagonalSquare]
  apply sum_congr rfl
  intro k _
  rw [native_transform,odd_weight]
  norm_num [spatialNorm,oddScale]
  ring

def widthWord (e : Fin 9) : ℕ := nodesQ32 e.succ-nodesQ32 e.castSucc

theorem width_word (e : Fin 9) : (widthWord e : ℚ)/2^32=width e := by
  have h : nodesQ32 e.castSucc≤nodesQ32 e.succ :=
    (t9.increasing (by change e.val<e.val+1; omega : e.castSucc<e.succ)).le
  simp only [widthWord,Nat.cast_sub h,width,PiecewisePolynomial.Mesh.width,
    PiecewisePolynomial.Mesh.left,PiecewisePolynomial.Mesh.right,PiecewisePolynomial.Mesh.node,t9]
  ring

def rawSpatialTotal (a : Fin 9 → Index → ℚ) : ℚ :=
  ∑ e,(widthWord e : ℚ)*nativeSquare (a e)

theorem spatial_total_normalized (a : Fin 9 → Index → ℚ) :
    rawSpatialTotal a/normDenominator=timeProductMoment (tensorPieces a) (tensorPieces a) := by
  rw [diagonal_moment_eq]
  simp only [rawSpatialTotal,sum_div,normDenominator]
  apply sum_congr rfl
  intro e _
  rw [show (widthWord e : ℚ)*nativeSquare (a e)/(2^32*spatialNorm)=
    ((widthWord e : ℚ)/2^32)*(nativeSquare (a e)/spatialNorm) by ring]
  rw [width_word,native_square_normalized]

theorem diagonal_smul (r : ℚ) (a : Index → ℚ) :
    diagonalSquare (fun i => r*a i)=r^2*diagonalSquare a := by
  have ht (k : Index) : transformed (fun i => r*a i) k=r*transformed a k := by
    simp only [transformed,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [diagonalSquare,ht,mul_pow,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem normalized_spatial_total (a : Fin 9 → Index → ℚ) (R : ℚ) :
    rawSpatialTotal a/(R^2*normDenominator)=
      timeProductMoment (tensorPieces (fun e i => a e i/R))
        (tensorPieces (fun e i => a e i/R)) := by
  rw [diagonal_moment_eq]
  have h (e : Fin 9) : diagonalSquare (fun i => a e i/R)=diagonalSquare (a e)/R^2 := by
    simpa only [div_eq_mul_inv,mul_comm,inv_pow] using diagonal_smul R⁻¹ (a e)
  simp only [h]
  calc
    _=(rawSpatialTotal a/normDenominator)/R^2 := by ring
    _=(∑ e,width e*diagonalSquare (a e))/R^2 := by
      rw [spatial_total_normalized,diagonal_moment_eq]
    _=_ := by rw [sum_div]; apply sum_congr rfl; intro e _; ring

end
end Navier.FreeSurface.PiecewiseCharge.ChartMoments
