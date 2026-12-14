import Max.BackwardEuler.SwitchedQuadraticEnvelopeQuartic

/-! # Closed active rows and the real rate obstruction for the six-piece envelope -/

namespace Max.SwitchedQuadraticEnvelope

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix NNReal Topology

private theorem jFirst_nonneg (u v w : ℝ)
    (huv : 0 ≤ u*v) (hvw : 0 ≤ v*w) (hc : 0 ≤ v^2-u^2-w^2) :
    0 ≤ (4/5)*(u^2+w^2) + 2*u*w := by
  by_cases hv : v = 0
  · subst v
    have hu : u = 0 := sq_eq_zero_iff.mp (by nlinarith only [hc, sq_nonneg u, sq_nonneg w])
    have hw : w = 0 := sq_eq_zero_iff.mp (by nlinarith only [hc, sq_nonneg u, sq_nonneg w])
    simp [hu, hw]
  · have hprod := mul_nonneg huv hvw
    have hidentity : (u*v)*(v*w) = (u*w)*v^2 := by ring
    rw [hidentity] at hprod
    have huw := nonneg_of_mul_nonneg_left hprod (sq_pos_of_ne_zero hv)
    exact add_nonneg (by positivity) (by
      simpa [mul_assoc] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) huw)

/-- The first-mode row of `J` also has a direct sign proof from its three structural guards. -/
theorem selected_derivative_nonpos_direct (y : Aug → ℝ)
    (hi : ∀ j, eval (pieces j) y ≤ eval (pieces 2) y) :
    eval (generatorDerivative (generator 0) (pieces 2)) y ≤ 0 := by
  apply neg_nonneg.mp
  rw [negative_derivative_eval]
  obtain ⟨huv, hvw, hc⟩ := guard_eval y
  simp only [eval_sub] at huv hvw hc
  exact jFirst_nonneg _ _ _ (huv ▸ sub_nonneg.mpr (hi 3))
    (hvw ▸ sub_nonneg.mpr (hi 4)) (hc ▸ sub_nonneg.mpr (hi 5))

private theorem oppositeSignBranch (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hk : 0 ≤ b^2+a*b-a^2-c^2) : 0 ≤ (4/5)*(a^2+c^2)-2*a*c+a*b := by
  have hfactor : 0 ≤ (2*b+c)*(2*b-c) := by
    calc
      0 ≤ b^2+a*b-a^2-c^2 + (a-b/2)^2 + (11/4)*b^2 :=
        add_nonneg (add_nonneg hk (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have hbc : 0 ≤ 2*b-c := by
    rcases eq_or_lt_of_le (show 0 ≤ 2*b+c by positivity) with hzero | hpos
    · linarith only [hzero, hb, hc]
    · exact nonneg_of_mul_nonneg_right hfactor hpos
  calc
    0 ≤ (3/4)*(a-c)^2 + (1/20)*(a^2+c^2) + a*(b-c/2) :=
      add_nonneg (by positivity) (mul_nonneg ha (by linarith only [hbc]))
    _ = _ := by ring

/-- The two comparisons with `J` and `Jc` suffice for the first-mode row of `Ju`. -/
private theorem juFirst_nonneg (u v w : ℝ)
    (huv : u*v ≤ 0) (hk : 0 ≤ v^2-u^2-w^2-u*v) :
    0 ≤ (4/5)*(u^2+w^2) + 2*u*w - u*v := by
  by_cases huw : 0 ≤ u*w
  · nlinarith only [huw, huv, sq_nonneg u, sq_nonneg w]
  · rcases mul_neg_iff.mp (lt_of_not_ge huw) with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · have hv := nonpos_of_mul_nonpos_right huv hu
      have hbranch := oppositeSignBranch u (-v) (-w) hu.le (neg_nonneg.mpr hv)
        (neg_nonneg.mpr hw.le) (by nlinarith only [hk])
      nlinarith only [hbranch]
    · have hv := nonneg_of_mul_nonpos_right huv hu
      have hbranch := oppositeSignBranch (-u) v w (neg_nonneg.mpr hu.le) hv hw.le
        (by nlinarith only [hk])
      nlinarith only [hbranch]

/-- All twelve derivatives are nonpositive on the closed active comparisons of
the corresponding piece. Each active row at a tie is covered. -/
theorem active_derivative_nonpos (m : Mode) (i : Piece) (y : Aug → ℝ)
    (hi : ∀ j, eval (pieces j) y ≤ eval (pieces i) y) :
    eval (generatorDerivative (generator m) (pieces i)) y ≤ 0 := by
  fin_cases m <;> fin_cases i
  case «0».«2» => exact selected_derivative_nonpos y hi
  all_goals
    apply neg_nonneg.mp
    rw [negative_derivative_eval]
    simp only [piece_eval] at hi
    generalize y (.inl 0) = u, y (.inl 1) = v, y (.inl 2) = w, y (.inr ()) = lam at hi ⊢
    norm_num [negativeDerivativeValue]
  · have h := hi 1
    norm_num [pieceValue, Matrix.cons_val] at h
    nlinarith only [h, sq_nonneg (u+w), sq_nonneg (u-w)]
  · positivity
  · apply sub_nonneg.mp
    apply juFirst_nonneg u v w
    · have h := hi 2
      norm_num [pieceValue, Matrix.cons_val] at h
      linarith only [h]
    · have h := hi 5
      norm_num [pieceValue, Matrix.cons_val] at h
      linarith only [h]
  · have huv := hi 2
    have hk := hi 5
    norm_num [pieceValue, Matrix.cons_val] at huv hk
    have h := juFirst_nonneg w v u (by linarith only [huv]) (by linarith only [hk])
    linarith only [h]
  · positivity
  · have h := hi 1
    norm_num [pieceValue, Matrix.cons_val] at h
    nlinarith only [h, sq_nonneg (u+w), sq_nonneg v]
  · positivity
  · positivity
  · have h := hi 2
    norm_num [pieceValue, Matrix.cons_val] at h
    nlinarith only [h, sq_nonneg (v-(u+w)/8), sq_nonneg (u+w)]
  · have h := hi 2
    norm_num [pieceValue, Matrix.cons_val] at h
    nlinarith only [h, sq_nonneg (v-(u+w)/8), sq_nonneg (u+w)]
  · positivity

/-- The exact cap and anchor checks give the read bound for every chronological
word of arbitrary nonnegative durations. -/
theorem read_sq_le (word : List (Mode × ℝ≥0)) (x : Coord → ℝ) :
    (model.read (run model.apply word x) - model.read x)^2 ≤
      3 * (eval model.gram x - eval model.gram (run model.apply word x)) := by
  simpa only [show (model.budget : ℝ) = 3 by norm_num [model]] using
    read_sq_le_of_activeGeneratorDerivatives (m := model) active_derivative_nonpos
      cap_checked terminal_checked word x

/-- The positive semidefinite lift separates the selected derivative from the
cone of feasible rate residuals. -/
def separator : Form Aug := four (four 1 0 (-1) 0) (four 0 2 0 0)
  (four (-1) 0 1 0) (four 0 0 0 (51/5))

private def separatorMinus {K : Type*} [Zero K] [One K] [Neg K] : Aug → K := four 1 0 (-1) 0

private def separatorV {K : Type*} [Zero K] [One K] : Aug → K := four 0 1 0 0

private def separatorLambda {K : Type*} [Zero K] [One K] : Aug → K := four 0 0 0 1

def separatorFactor : PsdFactor Aug :=
  ⟨four 1 2 (51/5) 0, four separatorMinus separatorV separatorLambda 0⟩

theorem separator_psd_checked : checkPsd separator separatorFactor = true := by
  decide +kernel

theorem comparison_trace (j : Piece) : ((pieces 2 - pieces j) * separator).trace = 0 := by
  fin_cases j <;> decide +kernel

theorem derivative_trace :
    (generatorDerivative (generator 0) (pieces 2) * separator).trace = 2/5 := by
  decide +kernel

private noncomputable def pairing (q : (Aug → ℝ) → ℝ) : ℝ :=
  q separatorMinus + 2 * q separatorV + (51/5) * q separatorLambda

private theorem pairing_eq_trace (h : Form Aug) :
    pairing (eval h) = ((h * separator).trace : ℝ) := by
  simp [pairing, eval, separator, separatorMinus, separatorV, separatorLambda, four, mulVec,
    dotProduct, trace, diag, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- Even arbitrary real constant rates fail to bound the first-mode derivative
of `J` globally. The lift pairs to zero with every actual piece comparison. -/
theorem fails_rate_comparison (rates : Piece → ℝ) :
    ∃ y : Aug → ℝ, ∑ j, rates j * (eval (pieces j) y - eval (pieces 2) y) <
      eval (generatorDerivative (generator 0) (pieces 2)) y := by
  by_contra! h
  have hpair : pairing (eval (generatorDerivative (generator 0) (pieces 2))) ≤
      pairing (fun y => ∑ j, rates j * (eval (pieces j) y - eval (pieces 2) y)) := by
    exact add_le_add (add_le_add (h separatorMinus)
      (mul_le_mul_of_nonneg_left (h separatorV) (by norm_num)))
      (mul_le_mul_of_nonneg_left (h separatorLambda) (by norm_num))
  have hzero : pairing (fun y => ∑ j, rates j * (eval (pieces j) y - eval (pieces 2) y)) = 0 := calc
    _ = ∑ j, -(rates j) * pairing (eval (pieces 2 - pieces j)) := by
      simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [eval_sub]
      ring
    _ = 0 := by simp [pairing_eq_trace, comparison_trace]
  rw [hzero, pairing_eq_trace, derivative_trace] at hpair
  norm_num at hpair

theorem rate_row_rejected (row : GeneratorRow Piece Coord) :
    checkGeneratorRow (generator 0) pieces 2 row = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨y, hy⟩ := fails_rate_comparison (fun j => row.rates j)
  exact (generator_bound_of_checkGeneratorRow h).2 y |>.not_gt hy

def strictPoint : Aug → ℝ := four 1 2 1 10

theorem strict_point_active (j : Piece) (hj : j ≠ 2) :
    eval (pieces j) strictPoint < eval (pieces 2) strictPoint := by
  fin_cases j <;> norm_num [piece_eval, pieceValue, strictPoint, four, Matrix.cons_val_two] at hj ⊢
  exact hj rfl

private theorem continuous_eval (h : Form Aug) : Continuous (eval h) := by
  change Continuous fun y : Aug → ℝ => eval h y
  simp only [eval, mulVec, dotProduct]
  fun_prop

/-- The selected active region contains an open neighborhood of the strict point. -/
theorem strict_activity_neighborhood :
    {y : Aug → ℝ | ∀ j, eval (pieces j) y ≤ eval (pieces 2) y} ∈ 𝓝 strictPoint := by
  let s : Set (Aug → ℝ) := ⋂ j : {i : Piece // i ≠ 2},
    {y | eval (pieces j.1) y < eval (pieces 2) y}
  have hopen : IsOpen s := by
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_eval _) (continuous_eval _)
  have hmem : strictPoint ∈ s := Set.mem_iInter.mpr fun j => strict_point_active j.1 j.2
  apply Filter.mem_of_superset (hopen.mem_nhds hmem)
  intro y hy j
  by_cases hj : j = 2
  · simp [hj]
  · exact ((Set.mem_iInter.mp hy) ⟨j, hj⟩).le

/-- A linear equation over the reals that vanishes throughout the selected
active region has zero coefficients. This includes rational equations. -/
theorem no_forced_linear_face (coeff : Aug → ℝ)
    (h : ∀ y : Aug → ℝ, (∀ j, eval (pieces j) y ≤ eval (pieces 2) y) → coeff ⬝ᵥ y = 0) :
    coeff = 0 := by
  let lin : (Aug → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ coeff
  have hker : (LinearMap.ker lin : Set (Aug → ℝ)) ∈ 𝓝 strictPoint :=
    Filter.mem_of_superset strict_activity_neighborhood (fun y hy => LinearMap.mem_ker.mpr (h y hy))
  have htop : LinearMap.ker lin = ⊤ :=
    (LinearMap.ker lin).eq_top_of_nonempty_interior'
      ⟨strictPoint, mem_interior_iff_mem_nhds.mpr hker⟩
  funext i
  have hi : Pi.single i (1 : ℝ) ∈ LinearMap.ker lin := by simp [htop]
  simpa [lin, dotProductBilin] using (LinearMap.mem_ker.mp hi)

/-- All three structural guards are needed for the validity of this row. -/
theorem omitted_comparison_invalid (j : Fin 3) :
    ∃ y : Aug → ℝ, (∀ k : Piece, k ≠ ![3, 4, 5] j →
      eval (pieces k) y ≤ eval (pieces 2) y) ∧
      0 < eval (generatorDerivative (generator 0) (pieces 2)) y := by
  let points : Fin 3 → Aug → ℝ := ![four (-1) 2 1 10, four 1 2 (-1) 10, four 1 0 (-1) 10]
  refine ⟨points j, ?_, ?_⟩
  · intro k hk
    fin_cases j <;> fin_cases k <;>
      norm_num [piece_eval, pieceValue, points, four, Matrix.cons_val_two] at hk ⊢ <;>
      exact hk rfl
  · rw [← neg_lt_neg_iff, neg_zero, negative_derivative_eval]
    fin_cases j <;> norm_num [negativeDerivativeValue, points, four, Matrix.cons_val_two]

/-- The multiplier axis is a nonzero active contact with zero derivative. -/
theorem target_unit_contact :
    (∀ j, eval (pieces j) (four 0 0 0 1) ≤ eval (pieces 2) (four 0 0 0 1)) ∧
      eval (generatorDerivative (generator 0) (pieces 2)) (four 0 0 0 1) = 0 := by
  constructor
  · intro j
    fin_cases j <;> norm_num [piece_eval, pieceValue, four, Matrix.cons_val_two]
  · rw [← neg_eq_zero, negative_derivative_eval]
    norm_num [negativeDerivativeValue, four, Matrix.cons_val_two]

end Max.SwitchedQuadraticEnvelope

/-- info: 'Max.SwitchedQuadraticEnvelope.read_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticEnvelope.read_sq_le

/-- info: 'Max.SwitchedQuadraticEnvelope.rate_row_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticEnvelope.rate_row_rejected

/-- info: 'Max.SwitchedQuadraticEnvelope.no_forced_linear_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticEnvelope.no_forced_linear_face

/-- info: 'Max.SwitchedQuadraticEnvelope.omitted_comparison_invalid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SwitchedQuadraticEnvelope.omitted_comparison_invalid
