import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailBound
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailNative

/-! A coarse-cell trace estimate for the physical native projection of the moving Riesz vector. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailEnergy

noncomputable section

open Polynomial MeasureTheory RectangularSweep RangeCertificate GradientTailGeometry
open DegreeEdgeTraceRepair (coarsePair coarsePair_comm coarsePair_self_nonneg)
open RectangularSweep.RT0Weak (weakKernel)
open DirectionalSpectralMass (coarseTopRiesz probe bandMass)
open GradientTailBound.FiveCell (nativePart gradientTail)

private theorem axis_gram (i j : ℕ) :
    coarsePair (leg i) (leg j) = if i = j then 1/(2*(i:ℝ)+1) else 0 := by
  have below {r s : ℕ} (h : s < r) : coarsePair (leg r) (leg s) = 0 := by
    have hd : DegreeEdgeTraceRepair.mode s ∈ degreeLT ℝ r := by
      apply mem_degreeLT.mpr
      refine lt_of_le_of_lt (degree_le_natDegree) ?_
      simpa using h
    simp [leg,DegreeEdgeTraceRepair.mode_orthogonal r hd]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [if_neg h.ne,coarsePair_comm,below h]
  · rw [if_pos rfl]
    simp only [leg,map_smul,LinearMap.smul_apply,smul_eq_mul,DegreeEdgeTraceRepair.mode_mass]
    rw [← mul_assoc,← sq,pow_right_comm]
    norm_num
  · rw [if_neg h.ne',below h]

private theorem axis_energy {m : ℕ} (v : Fin m → ℝ) :
    coarsePair (∑ i, v i • leg i) (∑ j, v j • leg j) = ∑ i, (v i)^2/(2*(i:ℝ)+1) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul,LinearMap.smul_apply,smul_eq_mul,
    axis_gram, Finset.mul_sum, Fin.val_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite, div_eq_mul_inv, pow_two,mul_assoc]

/-- In the physical diagonal mass, the two coarse terminal tangential rows
retain their respective weights. The other slots have nonnegative energy. -/
theorem coarse_rows_le {k : ℕ} (x : Slot k → ℝ) :
    let f := axialX x 0 (Fin.last k)
    let g := axialY x 0 (Fin.last (k+1))
    coarsePair f f / (2*(k:ℝ)+1) + coarsePair g g / (2*((k+1:ℕ):ℝ)+1) ≤ ‖evaluate k x‖^2 := by
  let e (s : Slot k) := (slotMass s : ℝ)*x s*x s
  have nonneg (s : Slot k) : 0 ≤ e s := by
    dsimp only [e]
    rw [mul_assoc,← sq]
    exact mul_nonneg (by exact_mod_cast (slotMass_pos s).le) (sq_nonneg _)
  have coarse : (∑ d, e (0,d)) ≤ ‖evaluate k x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,evaluate_inner,massPair,dotProduct,Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun c : Cell => ∑ d, e (c,d))
      (fun c _ => Finset.sum_nonneg fun d _ => nonneg (c,d)) (Finset.mem_univ 0)
  apply le_trans _ coarse
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  unfold axialX axialY
  rw [axis_energy,axis_energy,Finset.sum_div,Finset.sum_div]
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _
  · refine le_trans ?_ (Finset.single_le_sum (f := fun j => e (0,.inl (i,j)))
      (fun j _ => nonneg _) (Finset.mem_univ (Fin.last k)))
    apply le_of_eq
    simp [e,slotMass,degrees,div_eq_mul_inv,pow_two]
    ring
  · refine le_trans ?_ (Finset.single_le_sum (f := fun j => e (0,.inr (i,j)))
      (fun j _ => nonneg _) (Finset.mem_univ (Fin.last (k+1))))
    apply le_of_eq
    simp [e,slotMass,degrees,div_eq_mul_inv,pow_two]
    ring

private theorem top_div {k : ℕ} {x : Slot k → ℝ} (h : DivergenceFree x) :
    axialY x 0 (Fin.last (k+1)) = (-(1:ℝ)/(2*(2*(k:ℝ)+1))) • (axialX x 0 (Fin.last k)).derivative := by
  apply Polynomial.funext
  intro s
  have hd := congrArg (top k) (h 0 s)
  have hadd q r : top k (q+r) = top k q + top k r := by
    simp [top,DegreeEdgeTraceRepair.topCoefficient,add_div,mul_add]
  have hz : top k 0 = 0 := by simp [top,DegreeEdgeTraceRepair.topCoefficient]
  rw [hadd,top_trace,top_derivative,top_trace,hz] at hd
  rw [eval_smul,smul_eq_mul]
  field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity]
  linarith only [hd]

private theorem derivative_pair (f : ℝ[X]) (h₀ : f.eval 0 = 0) :
    coarsePair f f.derivative = (f.eval 1)^2/2 := by
  have hd (s : ℝ) : HasDerivAt (fun t => (1/2 : ℝ)*(f.eval t)^2)
      (f.eval s * f.derivative.eval s) s := by
    have h := ((f.hasDerivAt s).mul (f.hasDerivAt s)).const_mul (1/2 : ℝ)
    rw [show f.eval s*f.derivative.eval s = (1/2:ℝ) *
        (f.derivative.eval s*f.eval s + f.eval s*f.derivative.eval s) by ring]
    simpa only [pow_two, Pi.mul_apply] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((f.continuous.mul f.derivative.continuous).intervalIntegrable (μ := volume) (0:ℝ) 1)
  change (∫ t in (0:ℝ)..1, f.eval t*f.derivative.eval t) = _
  rw [h,h₀]
  ring

/-- The west normal fixes the additive endpoint term. Vanishing native divergence
then makes the mixed pairing of the two terminal rows an east endpoint square. -/
theorem coarse_mixed_pair {k : ℕ} (x : Slot k → ℝ) (h : evaluate k x ∈ weakKernel) :
    coarsePair (axialX x 0 (Fin.last k)) (axialY x 0 (Fin.last (k+1))) =
      -(topX x 0 1)^2/(4*(2*(k:ℝ)+1)) := by
  have hw := congrArg (top k) (GradientTailNative.normal_of_weak x h).west
  rw [top_trace] at hw
  have h₀ : (axialX x 0 (Fin.last k)).eval 0 = 0 := by
    simpa [top,DegreeEdgeTraceRepair.topCoefficient] using hw
  have h₁ : (axialX x 0 (Fin.last k)).eval 1 = topX x 0 1 := by simp [axialX,topX,eval_finsetSum]
  rw [top_div (GradientTailNative.divergence_of_weak x h),map_smul,smul_eq_mul,derivative_pair _ h₀,h₁]
  field_simp [show 2*(k:ℝ)+1 ≠ 0 by positivity]
  ring

/-- An endpoint bound from the positive square of the two normalized rows. It
also covers a vanishing Riesz vector. -/
private theorem endpoint_of_rows (f g : ℝ[X]) {a b E T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (rows : coarsePair f f/a + coarsePair g g/b ≤ E)
    (pair : coarsePair f g = -T^2/(4*a)) (riesz : E * Real.sqrt a = T) :
    E ≤ 2*Real.sqrt a*Real.sqrt b := by
  let u := Real.sqrt a
  let v := Real.sqrt b
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  have hv : 0 < v := Real.sqrt_pos.mpr hb
  have ua : u^2 = a := Real.sq_sqrt ha.le
  have vb : v^2 = b := Real.sq_sqrt hb.le
  change E*u = T at riesz
  have hs := coarsePair_self_nonneg (u⁻¹ • f + v⁻¹ • g)
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,coarsePair_comm g f] at hs
  have cross : 0 ≤ coarsePair f f/a + (2/(u*v))*coarsePair f g + coarsePair g g/b := by
    convert hs using 1
    rw [← ua,← vb]
    ring
  have hes : (2/(u*v))*coarsePair f g = -(E^2/(2*u*v)) := by
    rw [pair,← riesz,mul_pow,ua]
    field_simp [ha.ne',hu.ne',hv.ne']
    ring
  rw [hes] at cross
  have sq : E^2 ≤ E*(2*u*v) := (div_le_iff₀ (show 0 < 2*u*v by positivity)).mp (by linarith only [cross,rows])
  by_contra! he
  have hE : 0 < E := (show 0 < 2*u*v by positivity).trans he
  nlinarith only [sq,mul_pos hE (sub_pos.mpr he)]

/-- Upper enclosure for the complete physical native Riesz projection at every
order, obtained on the intact coarse cell using the real native equations. -/
theorem native_energy_upper (k : ℕ) :
    ‖nativePart k‖^2 ≤ 2*Real.sqrt ((2*(k:ℝ)+1)*(2*(k:ℝ)+3)) := by
  have hn : nativePart k ∈ nativeSpace k := (nativeSpace k).starProjection_apply_mem _
  obtain ⟨x,hx⟩ := hn.1
  have hw : evaluate k x ∈ weakKernel := hx ▸ hn.2
  have hR := native_energy_topX x hx
  rw [eq_div_iff (show Real.sqrt (2*(k:ℝ)+1) ≠ 0 by positivity)] at hR
  have hm := coarse_rows_le x
  dsimp only at hm
  push_cast at hm
  have d : 2*((k:ℝ)+1)+1 = 2*(k:ℝ)+3 := by ring
  rw [d] at hm
  rw [← hx,Real.sqrt_mul (show 0 ≤ 2*(k:ℝ)+1 by positivity), ←mul_assoc]
  apply endpoint_of_rows _ _ (by positivity) (by positivity) hm (coarse_mixed_pair x hw) hR

theorem native_energy_strict (k : ℕ) : ‖nativePart k‖^2 < 4*((k+1:ℕ):ℝ) := by
  apply (native_energy_upper k).trans_lt
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  nlinarith

/-- Unconditional bounds for the registered continuum gradient tail and its
full quotient probe. -/
theorem gradient_and_probe (k : ℕ) :
    gradientTail k < ((k+1:ℕ):ℝ)/16 ∧ ‖probe k‖^2 < ((k+1:ℕ):ℝ)/4 :=
  GradientTailBound.FiveCell.strict_upper (native_energy_strict k)

local instance (k : ℕ) : FiniteDimensional ℝ (SelectedBand.FiveCell.trial k) :=
  LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) := Submodule.finiteDimensional_inf_left _ _

/-- Exact upper mass at the registered closed spectral band. -/
theorem registered_band_mass (k : ℕ) :
    bandMass (SelectedBand.FiveCell.operator k) (1/20) (2299/10000) (probe k) < ((k+1:ℕ):ℝ)/4 :=
  (DirectionalSpectralMass.bandMass_le_full _ _ _ _).trans_lt (gradient_and_probe k).2

/-- At the registered finite order the sharper band ceiling retains the unit
separation between the two squared denominators. -/
theorem order320 :
    bandMass (SelectedBand.FiveCell.operator 320) (1/20) (2299/10000) (probe 320) ≤
      Real.sqrt 412163/8 ∧ Real.sqrt 412163/8 < (321/4:ℝ) := by
  have h := native_energy_upper 320
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul, show (2*(320:ℝ)+1)*(2*320+3) = 412163 by norm_num] at h
  refine ⟨(DirectionalSpectralMass.bandMass_le_full _ _ _ _).trans
    ((GradientTailBound.FiveCell.upper_bounds 320).2.trans ?_),?_⟩
  · linarith
  · apply (div_lt_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Names of the four native rows used in the order-zero control. -/
theorem order_zero_row_labels :
    [rawNativeRow 0 0, rawNativeRow 0 11, rawNativeRow 0 14, rawNativeRow 0 17] =
    [.div 0 0 0, .normal 0 .west 0, .normal 0 .south 0, .normal 0 .north 0] := by decide

/-- At order zero the coarse top-trace functional is the sum of its divergence,
west and south residuals minus its north residual. These are the actual rows
of the compact matrix on the unit coarse square. -/
private theorem order_zero_functional {x : Slot 0 → ℝ} (hx : evaluate 0 x ∈ weakKernel) :
    topX x 0 1 = 0 := by
  let A := compactNativeMatrix 0
  let l := DirectionalSpectralMass.coarseTopSlot 0 0
  let r := DirectionalSpectralMass.coarseTopSlot 0 1
  have rowID : ∀ s : Slot 0, A 0 s + A 11 s + A 14 s - A 17 s =
      (if s = l then (1:ℚ) else 0) + (if s = r then 1 else 0) := by decide +kernel
  have hrow (i : Row 0) : ∑ s, (A i s:ℝ)*x s = 0 := by
    simpa only [A, Matrix.mulVec, Matrix.map_apply, Rat.coe_castHom, dotProduct,Pi.zero_apply]
      using congrFun ((compactNativeMatrix_exact 0 x).2 hx) i
  have hr (s : Slot 0) : (A 0 s:ℝ) + (A 11 s:ℝ) + (A 14 s:ℝ) - (A 17 s:ℝ) =
      (if s = l then (1:ℝ) else 0) + (if s = r then 1 else 0) := by
    simpa only [Rat.cast_sub,Rat.cast_add,apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_one,Rat.cast_zero]
      using congrArg ((↑) : ℚ → ℝ) (rowID s)
  have zero : x l + x r = 0 := by
    calc
      _ = ∑ s, ((if s = l then (1:ℝ) else 0) + (if s = r then 1 else 0))*x s := by
        simp [add_mul,ite_mul,Finset.sum_add_distrib]
      _ = ∑ s, ((A 0 s:ℝ)+(A 11 s:ℝ)+(A 14 s:ℝ)-(A 17 s:ℝ))*x s :=
        Finset.sum_congr rfl fun s _ => by rw [hr]
      _ = _ := by simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,hrow]; ring
  have hleg (n : ℕ) : (leg n).eval 1 = 1 := by
    rw [leg_eval, RangeCertificate.mode, sub_self, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_zero_eq_eval_zero, EndpointRecovery.legendre_at_zero, map_one]
  unfold topX
  simp_rw [hleg,mul_one]
  change (∑ i : Fin 2, x (0,.inl (i,Fin.last 0))) = 0
  rw [Fin.sum_univ_two]
  exact zero

/-- Degenerate-order control on the actual norm, probe and continuum tail. -/
theorem order_zero : nativePart 0 = 0 ∧ probe 0 = 0 ∧ gradientTail 0 = 0 := by
  have hn : nativePart 0 ∈ nativeSpace 0 := (nativeSpace 0).starProjection_apply_mem _
  obtain ⟨x,hx⟩ := hn.1
  have hw : evaluate 0 x ∈ weakKernel := hx ▸ hn.2
  have hE := native_energy_topX x hx
  rw [order_zero_functional hw,zero_div,hx] at hE
  have hz : nativePart 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hE)
  have hb : (probe 0 : PatchField) = 0 := by
    change (nativeQuotient 0).starProjection (SelectedBand.FiveCell.cutoff (nativePart 0)) = 0
    rw [hz,map_zero,map_zero]
  have hb' : probe 0 = 0 := Subtype.ext hb
  exact ⟨hz,hb',by simp [gradientTail,GradientTailBound.tail,hb']⟩

open Filter Topology

/-- The eventual finite lower certificates now suffice for both real liminfs.
The physical energy upper envelope is supplied by the coarse native rows. -/
theorem liminf_of_inputs (data : ∀ᶠ k in atTop, Nonempty (GradientTailBound.FiveCell.Inputs k)) :
    1/472392 ≤ liminf (fun k : ℕ => gradientTail k/(k:ℝ)) atTop ∧
    1/5832 ≤ liminf (fun k : ℕ => ‖probe k‖^2/(k:ℝ)) atTop :=
  GradientTailBound.FiveCell.liminf_lower data (Eventually.of_forall fun k => (native_energy_strict k).le)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailEnergy
