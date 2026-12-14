import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Traces
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel

/-! A degree-preserving vertical primitive for a physically native padded field. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open Polynomial Finset RectangularSweep RangeCertificate PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep.Reflection (square)

abbrev Input (k : ℕ) := Fin (fieldSize five.rects.length k) → ℚ
abbrev rect (c : Fin 5) := rk (packetCellToSweep c)
abbrev side (c : Fin 5) := (square (packetCellToSweep c)).side
abbrev velocity {k : ℕ} (ξ : Input k) (c : Fin 5) := fieldPoly k ξ (rect c)

def row {k : ℕ} (ξ : Input k) (c : Fin 5) (m b : ℕ) : ℝ[X] :=
  ∑ a ∈ range (k+2), monomial a (fc ξ (rect c) m a b : ℝ)

theorem row_coeff {k : ℕ} (ξ : Input k) (c : Fin 5) (m a b : ℕ) :
    (row ξ c m b).coeff a=(fc ξ (rect c) m a b : ℝ) := by
  classical
  unfold row
  simp only [finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rfl
  · rename_i h
    rw [fc_eq_zero ξ _ _ _ _ (by omega),Rat.cast_zero]

theorem row_caps {k : ℕ} (ξ : Input k) (c : Fin 5) (m b : ℕ) :
    row ξ c m b ∈ degreeLE ℝ (k+1) := by
  apply (degreeLE ℝ (k+1)).sum_mem
  intro a ha
  exact mem_degreeLE.mpr ((degree_monomial_le _ _).trans (by exact_mod_cast (show a≤k+1 by
    have := mem_range.mp ha; omega)))

theorem velocity_eq {k : ℕ} (ξ : Input k) (c : Fin 5) (m : ℕ) (s t : ℝ) :
    velocity ξ c m s t=∑ b ∈ range (k+2), (row ξ c m b).eval s*t^b := by
  change (∑ a ∈ _, ∑ b ∈ _, _) = _
  rw [Finset.sum_comm]
  simp [row,eval_finsetSum,eval_monomial,Finset.sum_mul]

theorem row_derivative {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5)
    (b : ℕ) (hb : b<k+1) : (row ξ c 0 b).derivative = -((b:ℝ)+1) • row ξ c 1 (b+1) := by
  ext a
  simp only [coeff_derivative,coeff_smul,row_coeff,smul_eq_mul]
  by_cases ha : a<k+2
  · have eqn := divC_eq_zero_of_rows k ξ (padded_le_rtSpace five k _ hξ)
      (fun r a b hr ha hb => rowValue_eq_zero_of_native k ξ hξ _ (List.mem_append_right _
        (div_mem_nativeRows r a b hr ha hb))) (rect c) (rk_lt _) a b ha (by omega)
    have realEq := congrArg (fun q : ℚ => (q : ℝ)) eqn
    unfold divC at realEq
    push_cast at realEq
    rw [← side_hx _,← side_hy _] at realEq
    have hs := (square (packetCellToSweep c)).side_pos.ne'
    field_simp [hs] at realEq
    linarith
  · rw [fc_eq_zero ξ _ 0 (a+1) b (by omega),fc_eq_zero ξ _ 1 a (b+1) (by omega)]
    simp

theorem top_row_zero {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) :
    row ξ c 0 (k+1)=0 := by
  ext a
  simp [row_coeff,fc_padA' k ξ (padded_le_rtSpace five k _ hξ)]

theorem horizontal_series {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) (s t : ℝ) :
    velocity ξ c 0 s t=∑ b ∈ range (k+1), (row ξ c 0 b).eval s*t^b := by
  rw [velocity_eq,Finset.sum_range_succ,top_row_zero hξ]
  simp

theorem vertical_series {k : ℕ} (ξ : Input k) (c : Fin 5) (s t : ℝ) :
    velocity ξ c 1 s t= (row ξ c 1 0).eval s+
      ∑ b ∈ range (k+1), (row ξ c 1 (b+1)).eval s*t^(b+1) := by
  rw [velocity_eq,Finset.sum_range_succ']
  simp [add_comm]

def stripPrimitive {k : ℕ} (ξ : Input k) (c : Fin 5) (t : ℝ) : ℝ[X] :=
  ∑ b ∈ range (k+1), (side c*t^(b+1)/((b:ℝ)+1)) • row ξ c 0 b

theorem strip_caps {k : ℕ} (ξ : Input k) (c : Fin 5) (t : ℝ) :
    stripPrimitive ξ c t ∈ degreeLE ℝ (k+1) :=
  Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (row_caps ξ c 0 b)

theorem strip_zero {k : ℕ} (ξ : Input k) (c : Fin 5) : stripPrimitive ξ c 0=0 := by
  simp [stripPrimitive]

theorem strip_y {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) (s t : ℝ) :
    HasDerivAt (fun y => (stripPrimitive ξ c y).eval s) (side c*velocity ξ c 0 s t) t := by
  have term (b : ℕ) : HasDerivAt
      (fun y : ℝ => side c*y^(b+1)/((b:ℝ)+1)*(row ξ c 0 b).eval s)
      (side c*((row ξ c 0 b).eval s*t^b)) t := by
    have h := (((hasDerivAt_pow (b+1) t).const_mul (side c)).div_const ((b:ℝ)+1)).mul_const
      ((row ξ c 0 b).eval s)
    convert h using 1 <;> first | rfl | (push_cast; field_simp)
  simpa only [stripPrimitive,eval_finsetSum,eval_smul,smul_eq_mul,horizontal_series hξ,
    Finset.mul_sum] using HasDerivAt.fun_sum fun b (_ : b ∈ range (k+1)) => term b

theorem strip_x {k : ℕ} {ξ : Input k} (hξ : ξ ∈ nativeKernel five k) (c : Fin 5) (s t : ℝ) :
    (stripPrimitive ξ c t).derivative.eval s =
      -(side c)*(velocity ξ c 1 s t-velocity ξ c 1 s 0) := by
  rw [vertical_series ξ c s t,vertical_series ξ c s 0]
  simp only [zero_pow (Nat.succ_ne_zero _),mul_zero,sum_const_zero,add_zero,add_sub_cancel_left]
  unfold stripPrimitive
  rw [derivative_sum]
  simp only [map_smul,eval_finsetSum,eval_smul,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [row_derivative hξ c b (mem_range.mp hb),eval_smul,smul_eq_mul]
  field_simp

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
