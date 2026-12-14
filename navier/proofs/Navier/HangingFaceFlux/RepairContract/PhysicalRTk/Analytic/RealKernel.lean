import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Flux

/-! Real scalar extension of the padded native kernel. The cell tests have rational pairings on
rational fields. The segment tests have rational pairings after the cell tests eliminate the
divergence. Expanding the coordinates in a rational basis transfers these detections to real fields.
-/

open MeasureTheory Finset Matrix

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep
open RectangularSweep.Reflection (V square)

noncomputable section

/-- Evaluate real padded coefficients in the same cellwise monomial coordinates as `evalRTk`. -/
def evalRTkReal (k : ℕ) : (Fin (fieldSize five.rects.length k) → ℝ) →ₗ[ℝ] Broken V :=
  Fintype.linearCombination ℝ (fun j => evalRTk k (Pi.single j 1))

private theorem fc_single_sum {k : ℕ} (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (r c a b : ℕ) : (fc ξ r c a b : ℝ) =
      ∑ j, (ξ j : ℝ) * (fc (Pi.single j 1) r c a b : ℝ) := by
  by_cases h : r < 5 ∧ c < 2 ∧ a < k + 2 ∧ b < k + 2
  · simp only [fc, dif_pos h, Pi.single_apply, apply_ite (fun q : ℚ => (q : ℝ)),
      Rat.cast_one, Rat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  · simp only [fc, dif_neg h, Rat.cast_zero, mul_zero, Finset.sum_const_zero]

private theorem fieldPoly_single_sum (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (r c : ℕ) (X Y : ℝ) : fieldPoly k ξ r c X Y =
      ∑ j, (ξ j : ℝ) * fieldPoly k (Pi.single j 1) r c X Y := by
  simp only [fieldPoly, Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := range (k + 2))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := univ) (t := range (k + 2))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fc_single_sum ξ, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem cellField_single_sum (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (i : Cell) (z : ℂ) : cellField k ξ i z =
      ∑ j, (ξ j : ℝ) • cellField k (Pi.single j 1) i z := by
  apply Complex.ext
  · simpa only [cellField, Complex.re_sum, Complex.smul_re, smul_eq_mul] using
      fieldPoly_single_sum k ξ (rk i) 0 (locX i z) (locY i z)
  · simpa only [cellField, Complex.im_sum, Complex.smul_im, smul_eq_mul] using
      fieldPoly_single_sum k ξ (rk i) 1 (locX i z) (locY i z)

/-- Real evaluation extends the rational padded evaluation. -/
theorem evalRTkReal_cast (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    evalRTkReal k (fun j => (ξ j : ℝ)) = evalRTk k ξ := by
  apply WithLp.ofLp_injective
  funext i
  simp only [evalRTkReal, Fintype.linearCombination_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply]
  apply Lp.ext
  have hbasis : ∀ᵐ z ∂volume.restrict (square i).cell, ∀ j,
      (((ξ j : ℝ) • evalRTk k (Pi.single j 1) i : V i) : ℂ → ℂ) z =
        (ξ j : ℝ) • cellField k (Pi.single j 1) i z := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [Lp.coeFn_smul (ξ j : ℝ) (evalRTk k (Pi.single j 1) i),
      evalRTk_ae k (Pi.single j 1) i] with z h₁ h₂
    simpa only [Pi.smul_apply, h₂] using h₁
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun j => (ξ j : ℝ) • evalRTk k (Pi.single j 1) i),
    evalRTk_ae k ξ i, hbasis] with z hsum hξ hbasis
  rw [hsum, hξ, cellField_single_sum]
  exact Finset.sum_congr rfl fun j _ => hbasis j

private def rationalBubbleMoment (n : ℕ) : ℚ :=
  1 / ((n : ℚ) + 3) - 2 / ((n : ℚ) + 4) + 1 / ((n : ℚ) + 5)

private theorem bubbleMoment_cast (n : ℕ) : bubbleMoment n = (rationalBubbleMoment n : ℝ) := by
  unfold bubbleMoment
  calc
    _ = ∫ t in (0 : ℝ)..1, t ^ (n + 2) - 2 * t ^ (n + 3) + t ^ (n + 4) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [pow_add]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · norm_num [integral_pow, rationalBubbleMoment, Nat.cast_add, add_assoc, div_eq_mul_inv]
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem pairing_cellTest_rational (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (i : Cell) (a' b' : ℕ) : ∃ q : ℚ,
      inner ℝ (RT0Weak.gradientField (cellTest i a' b') (cellTest_contDiff i a' b'))
        (evalRTk k ξ) = (q : ℝ) := by
  refine ⟨-(cellSide i ^ 10 * ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
    divC (five.hx (rk i)) (five.hy (rk i)) (fun a b => fc ξ (rk i) 0 a b)
      (fun a b => fc ξ (rk i) 1 a b) a b *
        (rationalBubbleMoment (a + a') * rationalBubbleMoment (b + b'))), ?_⟩
  rw [pairing_cellTest, (square_data i).2.2]
  push_cast
  simp only [bubbleMoment_cast]

private theorem pairing_segTest_rational (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (s : Fin 15) (m : ℕ) (hdiv : ∀ (i : Cell) (X Y : ℝ), divPoly k ξ (rk i) X Y = 0) :
    ∃ q : ℚ, inner ℝ (RT0Weak.gradientField (segTest s m) (segTest_contDiff s m))
        (evalRTk k ξ) = (q : ℝ) := by
  refine ⟨segSign s * (1 / 256 * segLen s ^ 5 * ∑ n ∈ range (k + 2),
    rowValue five k (segRow s n) ξ * rationalBubbleMoment (n + m)), ?_⟩
  rw [pairing_segTest k ξ s m hdiv]
  push_cast
  simp only [bubbleMoment_cast]

private theorem rationalParts {ι : Type*} [Finite ι] (x : ι → ℝ) :
    ∃ (n : ℕ) (weight : Fin n → ℝ) (ξ : Fin n → ι → ℚ), LinearIndependent ℚ weight ∧
      x = ∑ j, weight j • (fun i => (ξ j i : ℝ)) := by
  let S := Submodule.span ℚ (Set.range x)
  letI : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let basis := Module.finBasis ℚ S
  let entry (i : ι) : S := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨_, fun j => (basis j : ℝ), fun j i => basis.repr (entry i) j,
    basis.linearIndependent.map' S.subtype (Submodule.ker_subtype S), ?_⟩
  funext i
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
    Rat.smul_def, smul_eq_mul, mul_comm, entry] using
    (congrArg S.subtype (basis.sum_repr (entry i))).symm

private theorem rationalParts_eq_zero {n : ℕ} {weight : Fin n → ℝ}
    (hindep : LinearIndependent ℚ weight) {q : Fin n → ℚ}
    (h : ∑ j, weight j * (q j : ℝ) = 0) : ∀ j, q j = 0 :=
  Fintype.linearIndependent_iff.mp hindep q (by simpa only [Rat.smul_def, mul_comm] using h)

private theorem pairing_rationalParts_eq_zero {k n : ℕ} {weight : Fin n → ℝ}
    (hindep : LinearIndependent ℚ weight) {ξ : Fin n → Fin (fieldSize five.rects.length k) → ℚ}
    {v probe : Broken V} (hv : v = ∑ j, weight j • evalRTk k (ξ j))
    (hrat : ∀ j, ∃ q : ℚ, inner ℝ probe (evalRTk k (ξ j)) = (q : ℝ))
    (h : inner ℝ probe v = 0) : ∀ j, inner ℝ probe (evalRTk k (ξ j)) = 0 := by
  choose q hq using hrat
  rw [hv, inner_sum] at h
  simp only [inner_smul_right, hq] at h
  intro j
  rw [hq, rationalParts_eq_zero hindep h j, Rat.cast_zero]

/-- The real padded native rows detect exactly the weak kernel of the evaluated field. -/
theorem nativeKernelReal_iff (k : ℕ) (x : Fin (fieldSize five.rects.length k) → ℝ) :
    ((padded five k (nativeRows five k)).map (Rat.castHom ℝ)) *ᵥ x = 0 ↔
      evalRTkReal k x ∈ RT0Weak.weakKernel := by
  obtain ⟨n, weight, ξ, hindep, hx⟩ := rationalParts x
  let A := padded five k (nativeRows five k)
  have hrows (r) : (A.map (Rat.castHom ℝ) *ᵥ x) r =
      ∑ j, weight j * ((A *ᵥ ξ j) r : ℝ) := by
    rw [← Matrix.mulVecLin_apply, hx, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (weight j * ·) ?_
    exact (RingHom.map_mulVec (Rat.castHom ℝ) A (ξ j) r).symm
  have hfield : evalRTkReal k x = ∑ j, weight j • evalRTk k (ξ j) := by
    rw [hx, map_sum]
    simp only [map_smul, evalRTkReal_cast]
  change A.map (Rat.castHom ℝ) *ᵥ x = 0 ↔ _
  constructor
  · intro h
    rw [hfield]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((nativeKernel_iff k (ξ j)).1 ?_)
    change A *ᵥ ξ j = 0
    funext r
    have hz : (A.map (Rat.castHom ℝ) *ᵥ x) r = 0 := congrFun h r
    rw [hrows] at hz
    exact rationalParts_eq_zero hindep hz j
  · intro h
    have hweak := (RT0Weak.weakKernel_iff _).1 h
    have hcell (j : Fin n) (i : Cell) (a' b' : ℕ) :=
      pairing_rationalParts_eq_zero hindep hfield (fun l => pairing_cellTest_rational k (ξ l) i a' b')
        (hweak _ (cellTest_contDiff i a' b')) j
    have hcoeff (j : Fin n) := divC_eq_zero_of_cell_pairing k (ξ j) (hcell j)
    have hdiv (j : Fin n) (i : Cell) (X Y : ℝ) : divPoly k (ξ j) (rk i) X Y = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
        rw [hcoeff j (rk i) (rk_lt i) a b (mem_range.mp ha) (mem_range.mp hb), Rat.cast_zero,
          zero_mul, zero_mul]
    have hnative (j : Fin n) : ξ j ∈ nativeKernel five k :=
      native_of_rows k (ξ j) (fun r hr a ha b hb => hcoeff j r hr a b ha hb) fun s m hm =>
        segRow_eq_zero_of_pairing k (ξ j) (hdiv j) s (fun m =>
          pairing_rationalParts_eq_zero hindep hfield
            (fun l => pairing_segTest_rational k (ξ l) s m (hdiv l))
            (hweak _ (segTest_contDiff s m)) j) m hm
    funext r
    rw [hrows]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : A *ᵥ ξ j = 0 := hnative j
    simp [hj]

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
