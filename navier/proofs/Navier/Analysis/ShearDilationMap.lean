import Navier.Analysis.ShearFourierBranch

/-!
# Pullback of trajectories to a common time interval
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T S : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (hS : S ∈ Icc (0.598 : ℝ) 0.7)

include hT hS in
private theorem mapsTo_slab : MapsTo (fun t => S / T * t) (Icc 0 T) (Icc 0 S) := by
  have ht : 0 < T := by linarith [hT.1]
  have hs : 0 < S := by linarith [hS.1]
  intro t h
  exact ⟨mul_nonneg (by positivity) h.1, (mul_le_mul_of_nonneg_left h.2
    (div_nonneg hs.le ht.le)).trans_eq (div_mul_cancel₀ _ ht.ne')⟩

def dilateTime : C(Icc (0 : ℝ) T, Icc (0 : ℝ) S) :=
  ⟨fun t => ⟨S / T * t.val, mapsTo_slab hT hS t.property⟩, by fun_prop⟩

theorem dilateTime_start (b : Bool) :
    dilateTime hT hS (heatTime hT b) = heatTime hS b := by
  apply Subtype.ext
  cases b
  · exact mul_zero _
  · exact div_mul_cancel₀ _ (by linarith [hT.1])

private theorem dilateRow_le (x : Trajectory S) (k : K) :
    ‖(x.val k).comp (dilateTime hT hS)‖ ≤ ‖x.val k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => (x.val k).norm_coe_le_norm _

private def dilateValue (x : Trajectory S) : Series T :=
  seriesOf (fun k => (x.val k).comp (dilateTime hT hS))
    ((series_summable x.val).of_nonneg_of_le (fun _ => norm_nonneg _) (dilateRow_le hT hS x))

def dilate : Trajectory S →ₗ[ℝ] Trajectory T where
  toFun x := ⟨dilateValue hT hS x, fun k t => x.property.1 k (dilateTime hT hS t),
    fun k t => x.property.2 k (dilateTime hT hS t)⟩
  map_add' _ _ := Subtype.ext (lp.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))
  map_smul' _ _ := Subtype.ext (lp.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))

theorem dilate_le (x : Trajectory S) : ‖dilate hT hS x‖ ≤ ‖x‖ :=
  (norm_le_of_rows (dilateValue hT hS x) (fun k => ‖x.val k‖) (series_summable x.val)
    (dilateRow_le hT hS x)).trans_eq (tsum_norm x.val)

theorem coeff_dilate (x : Trajectory S) (k : K) (t : Icc (0 : ℝ) T) :
    coeff k (dilate hT hS x).val t = coeff k x.val (dilateTime hT hS t) := rfl

theorem observe_dilate (b : Bool) (x : Trajectory S) :
    observe (heatTime hT b) (dilate hT hS x) = observe (heatTime hS b) x := by
  apply lp.ext
  funext k
  change readout _ (dilate hT hS x).val k = readout _ x.val k
  rw [readout_apply, readout_apply, coeff_dilate, dilateTime_start]

private theorem source_dilate (b : Bool) (x y : Trajectory S) (k : K) (t : Icc (0 : ℝ) T) :
    source b (dilate hT hS x).val (dilate hT hS y).val k t =
      source b x.val y.val k (dilateTime hT hS t) := by
  cases b <;> simp only [source, Bool.false_eq_true, ↓reduceIte, B_apply, A_apply, coeff_dilate]

private theorem rate_dilate (b : Bool) (ε : ℝ) (z x y : Trajectory S) (k : K)
    (t : Icc (0 : ℝ) T) :
    rate b (dilate hT hS z).val
      (ε • pressure (source b (dilate hT hS x).val (dilate hT hS y).val)) k t =
    rate b z.val (ε • pressure (source b x.val y.val)) k (dilateTime hT hS t) := by
  simp only [rate, ContinuousMap.smul_apply, ContinuousMap.add_apply, lp.coeFn_smul,
    Pi.smul_apply, pressure_apply, source_dilate, shift_apply, decode_apply, coeff_dilate]

theorem dilate_equation (b : Bool) (ε : ℝ) (z x y : Trajectory S)
    (eq : Equation hS b z.val (ε • pressure (source b x.val y.val)))
    (k : K) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (heatEval hT (coeff k (dilate hT hS z).val))
      ((S / T) • rate b (dilate hT hS z).val
        (ε • pressure (source b (dilate hT hS x).val (dilate hT hS y).val)) k ⟨t, ht⟩)
      (Icc 0 T) t := by
  have dr : HasDerivWithinAt (fun s => S / T * s) (S / T) (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (S / T)).hasDerivWithinAt
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      heatEval hT (coeff k (dilate hT hS z).val) s =
        (heatEval hS (coeff k z.val) ∘ (fun u => S / T * u)) s := by
    rw [heatEval_eq hT _ hs, coeff_dilate, Function.comp_apply,
      heatEval_eq hS _ (mapsTo_slab hT hS hs)]
    rfl
  rw [rate_dilate]
  exact ((eq k _ (mapsTo_slab hT hS ht)).scomp t dr (mapsTo_slab hT hS)).congr he (he t ht)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.observe_dilate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.observe_dilate

/-- info: 'Navier.Shear.Nonlinear.Fourier.dilate_equation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dilate_equation

/-- info: 'Navier.Shear.Nonlinear.Fourier.dilate_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.dilate_le
