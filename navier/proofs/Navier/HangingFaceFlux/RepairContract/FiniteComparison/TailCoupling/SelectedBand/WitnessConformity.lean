import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Gradient
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.SixTests
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.GradientConverse
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Metric

/-! Weak conformity of a free scalar potential on the original five cells. The auxiliary
horizontal subdivision of the coarse cell evaluates two restrictions of its single polynomial. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessConformity

noncomputable section
open Finset Matrix MeasureTheory PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep.Reflection (square)
open FrozenTrace (gradient)

/-- Coefficients on the six auxiliary rectangles in the local monomial variables. -/
def splitCoeff (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (ρ e m : ℕ) : ℚ :=
  if ρ < 2 then ∑ d ∈ range (p+1), sc v 0 e d * tieCoeff (some ρ) d m
  else sc v (ρ-1) e m

/-- The potential on both coarse halves comes from the same source coefficients. -/
def splitScalar (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) := scalarOf p (splitCoeff p v)

private theorem split_trace (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (ρ : ℕ) (hρ : ρ < 6)
    (σ : Side) (m : ℕ) (hm : m < p+1) :
    traceCoeff p σ (fun e d => sc (splitScalar p v) ρ e d) m =
      traceCoeff p σ (splitCoeff p v ρ) m :=
  traceCoeff_congr p σ _ _ m hm fun e he d hd => sc_scalarOf p _ ρ e d hρ he hd

private theorem seam {p b : ℕ} (hb : b < p+1) :
    ∑ m ∈ range (p+1), tieCoeff (some 0) b m = tieCoeff (some 1) b 0 := by
  have h := tie_sum 0 b (p+1) hb 1
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one] at h
  have eq : (∑ m ∈ range (p+1), tieCoeff (some 0) b m : ℚ) = (1/2 : ℚ)^b := by
    apply (Rat.cast_injective (α := ℝ))
    push_cast
    exact h
  rw [eq]
  simp [tieCoeff]

/-- All six original interior trace constraints imply the seven auxiliary equalities,
including equality along the artificial coarse seam. There is no exterior scalar constraint. -/
theorem split_continuous (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) :
    splitScalar p v ∈ LinearMap.ker (continuityMatrix p).mulVecLin := by
  apply mem_T
  · intro f hf m hm
    obtain ⟨hL,hR,_⟩ := six_vface_spec f hf
    rw [split_trace _ _ _ hL _ m hm,split_trace _ _ _ hR _ m hm]
    simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact tied_vtie p v hv 0 1 (some 0) (by decide) (by decide) (by decide) (by decide) m hm
    · exact tied_vtie p v hv 0 2 (some 1) (by decide) (by decide) (by decide) (by decide) m hm
    · simpa [traceCoeff,splitCoeff,tieCoeff,Finset.mem_range.mpr hm,mul_ite] using
        tied_vtie p v hv 1 3 none (by decide) (by decide) (by decide) (by decide) m hm
    · simpa [traceCoeff,splitCoeff,tieCoeff,Finset.mem_range.mpr hm,mul_ite] using
        tied_vtie p v hv 2 4 none (by decide) (by decide) (by decide) (by decide) m hm
  · intro f hf m hm
    obtain ⟨hB,hA,_⟩ := six_hface_spec f hf
    rw [split_trace _ _ _ hB _ m hm,split_trace _ _ _ hA _ m hm]
    simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · change (∑ j ∈ range (p+1), ∑ d ∈ range (p+1), sc v 0 m d * tieCoeff (some 0) d j) = _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.mul_sum,seam (Finset.mem_range.mp hb)]
    · exact tied_hcont p v hv 1 2 (by decide) (by decide) (by decide) (by decide) m hm
    · exact tied_hcont p v hv 3 4 (by decide) (by decide) (by decide) (by decide) m hm

private theorem polynomial_split (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (j : ℕ) (hj : j < 2)
    (X Y : ℝ) :
    coeffPoly (p+1) (fun e d => (sc v 0 e d : ℝ)) X (((j : ℝ)+Y)/2) =
      coeffPoly (p+1) (fun e d => (splitCoeff p v j e d : ℝ)) X Y := by
  unfold coeffPoly
  simp only [splitCoeff,if_pos hj]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h (b : ℕ) (hb : b ∈ range (p+1)) :
      (sc v 0 e b : ℝ)*X^e*(((j : ℝ)+Y)/2)^b =
        ∑ m ∈ range (p+1), (sc v 0 e b : ℝ)*(tieCoeff (some j) b m : ℝ)*X^e*Y^m := by
    rw [← tie_sum j b (p+1) (Finset.mem_range.mp hb) Y,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl h,Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul]

private theorem scalar6_expanded (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (ρ : Fin 6) (z : ℂ) :
    scalar6 p (splitScalar p v) ρ z =
      rectScalar (p+1) (fun e d => (splitCoeff p v ρ e d : ℝ)) (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ) z := by
  unfold scalar6 rectScalar coeffPoly
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only
  rw [splitScalar,sc_scalarOf p _ ρ e d ρ.isLt (Finset.mem_range.mp he) (Finset.mem_range.mp hd)]

/-- The two formulas for each original scalar agree as polynomials in physical coordinates.
This equality holds on all of the plane, so their physical derivatives agree as well. -/
theorem scalar_restriction (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (ρ : Fin 6) :
    scalar5 p v (cellOf6 ρ) = scalar6 p (splitScalar p v) ρ := by
  funext z
  rw [scalar6_expanded]
  have half (j : ℕ) (hj : j < 2) :
      coeffPoly (p+1) (fun e d => (sc v 0 e d : ℝ)) z.re z.im =
      coeffPoly (p+1) (fun e d => (splitCoeff p v j e d : ℝ)) z.re
        ((z.im-(j : ℝ)/2)/(1/2)) := by
    rw [← polynomial_split p v j hj]
    congr 1
    ring
  fin_cases ρ
  · simpa [scalar5,rectScalar,cellOf6,rk,square,rectL,rectB,rectX,rectY] using half 0 (by decide)
  · simpa [scalar5,rectScalar,cellOf6,rk,square,rectL,rectB,rectX,rectY] using half 1 (by decide)
  all_goals norm_num [scalar5,cellOf6,rk,square,rectL,rectB,rectX,rectY,splitCoeff] <;> rfl

/-- Auxiliary evaluation recovers the actual gradient on all five unsplit trial cells. -/
theorem gradient_restriction (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) :
    scalarGradient5 p v = scalarGradient6 p (splitScalar p v) := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [(memLp_gradient (contDiff_scalar5 p v i) i).coeFn_toLp,
    (memLp_grad6 p (splitScalar p v) i).coeFn_toLp] with z h5 h6
  change ((memLp_gradient (contDiff_scalar5 p v i) i).toLp _) z =
    ((memLp_grad6 p (splitScalar p v) i).toLp _) z
  rw [h5,h6]
  fin_cases i
  · change gradient (scalar5 p v 0) z = belowSeam.indicator (gradient (scalar6 p (splitScalar p v) 0)) z +
      belowSeamᶜ.indicator (gradient (scalar6 p (splitScalar p v) 1)) z
    rw [← scalar_restriction p v 0,← scalar_restriction p v 1]
    by_cases h : z ∈ belowSeam <;> simp [h,cellOf6]
  · exact congrFun (congrArg gradient (scalar_restriction p v 2)) z
  · exact congrFun (congrArg gradient (scalar_restriction p v 4)) z
  · exact congrFun (congrArg gradient (scalar_restriction p v 5)) z
  · exact congrFun (congrArg gradient (scalar_restriction p v 3)) z

/-- Every free five-cell scalar satisfying the original tied trace rows defines a genuine
weak gradient, including the degree 1601 scalar in the order-1600 replay. -/
theorem five_gradient_mem_orthogonal (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) :
    scalarGradient5 p v ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [gradient_restriction]
  exact six_gradient_mem_orthogonal p (split_continuous p v hv)

private theorem compact_rational (k : ℕ) (x : RangeCertificate.Slot k → ℚ) :
    evalRTk k (RangeCertificate.legendreToPadded k *ᵥ x) =
      RangeCertificate.evaluate k (fun s => (x s : ℝ)) := by
  let c := RangeCertificate.legendreToPadded k
  have hcast : (c.map (Rat.castHom ℝ)) *ᵥ (fun s => (x s : ℝ)) = fun i => ((c *ᵥ x) i : ℝ) := by
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) c x i).symm
  rw [← RangeCertificate.evalRTkReal_compact]
  change _ = evalRTkReal k (c.map (Rat.castHom ℝ) *ᵥ (fun s => (x s : ℝ)))
  rw [hcast,evalRTkReal_cast]

/-- The equivalent field-side certificate uses rational Legendre coefficients and only
curls and tangential trace rows. The boundary normal and tangential data are free. -/
theorem compact_gradient_of_rows (k : ℕ) (x : RangeCertificate.Slot k → ℚ)
    (rows : (RangeCertificate.legendreToPadded k) *ᵥ x ∈ gradientRowKernel k) :
    RangeCertificate.evaluate k (fun s => (x s : ℝ)) ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [← compact_rational]
  exact orthogonal_of_gradientRowKernel rows

/-- The replay stores the rotation (∂y φ, −∂x φ) in RT slots. Multiplication by i
recovers the free scalar gradient in the ambient physical space. -/
def packetGradient (r : ℕ) (x : RangeCertificate.Slot r → ℚ) : RangeCertificate.PatchField :=
  Complex.I • RangeCertificate.evaluate r (fun s => (x s : ℝ))

/-- The quarter turn acts after evaluating the original RT slots. The padded target
permits the swapped component caps. -/
theorem packetGradient_eq_padded (r : ℕ) (x : RangeCertificate.Slot r → ℚ) :
    packetGradient r x = evalRTk r (rot90 r (RangeCertificate.legendreToPadded r *ᵥ x)) := by
  let ξ := RangeCertificate.legendreToPadded r *ᵥ x
  rw [packetGradient,← compact_rational]
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul Complex.I ((evalRTk r ξ) i),evalRTk_ae r ξ i,evalRTk_ae r (rot90 r ξ) i]
    with z hs hz hr
  change (Complex.I • ((evalRTk r ξ) i)) z = ((evalRTk r (rot90 r ξ)) i) z
  rw [hs,Pi.smul_apply,hz,hr,cellField_rot90]
  apply Complex.ext <;> simp [smul_eq_mul,Complex.mul_re,Complex.mul_im]

/-- Free-scalar gradient validity for the actual ordering and orientation of the packet. -/
theorem packetGradient_mem_orthogonal (r : ℕ) (x : RangeCertificate.Slot r → ℚ)
    (rows : rot90 r (RangeCertificate.legendreToPadded r *ᵥ x) ∈ gradientRowKernel r) :
    packetGradient r x ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [packetGradient_eq_padded]
  exact orthogonal_of_gradientRowKernel rows

/-- The stored scalar gradient has exactly the physical diagonal Legendre mass. -/
theorem packetGradient_norm_sq (r : ℕ) (x : RangeCertificate.Slot r → ℚ) :
    ‖packetGradient r x‖^2 =
      RangeCertificate.massPair (fun s => (RangeCertificate.slotMass s : ℝ))
        (fun s => (x s : ℝ)) (fun s => (x s : ℝ)) := by
  rw [packetGradient,norm_smul,Complex.norm_I,one_mul,← real_inner_self_eq_norm_sq,
    RangeCertificate.evaluate_inner]


/-- Replay of the signed mixed moment pairs the stored rotation with (u_y,−u_x). -/
theorem packetGradient_pair (r : ℕ) (x : RangeCertificate.Slot r → ℚ) (u : RangeCertificate.PatchField) :
    inner ℝ u (packetGradient r x) =
      inner ℝ ((-Complex.I) • u) (RangeCertificate.evaluate r (fun s => (x s : ℝ))) := by
  let J : RangeCertificate.PatchField →ₗᵢ[ℝ] RangeCertificate.PatchField := {
    toFun := fun w => Complex.I • w
    map_add' := smul_add _
    map_smul' := fun a v => smul_comm _ a v
    norm_map' := fun w => by simp [norm_smul] }
  have h := J.inner_map_map ((-Complex.I) • u) (RangeCertificate.evaluate r (fun s => (x s : ℝ)))
  change inner ℝ (Complex.I • ((-Complex.I) • u)) (packetGradient r x) = _ at h
  simpa [smul_smul] using h

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessConformity
