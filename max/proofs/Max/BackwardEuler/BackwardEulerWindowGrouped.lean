import Max.BackwardEuler.BackwardEulerWindowGroupedChecks
import Max.BackwardEuler.BackwardEulerWindowTaylor
import Max.BackwardEuler.BackwardEulerGroupedMoments

/-! # The exact law carried by a successful native grouped window certificate -/

namespace Max.BackwardEulerWindowGrouped

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowTaylor (taylor_lower_spec)
open Max.BackwardEulerGroupedMoments (GroupBox nominalVertex)
open Max.GuardFaceEulerWordCapture (passed_guard)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

/-- The node at a submitted index. -/
def node (cert : grouped.GroupedCertificate) (j : Fin (nodeCount cert)) : ℝ :=
  ratioAt cert.nodes j.val

/-- The mass in the submitted row for group `k` at node `j`. -/
def localWeight (cert : grouped.GroupedCertificate) (k : Fin (degreeCount cert + 1))
    (j : Fin (nodeCount cert)) : ℝ := localAt cert k.val j.val

/-- The corrected mass at a submitted group index. -/
def correctedWeight (cert : grouped.GroupedCertificate) (k : Fin (degreeCount cert + 1)) : ℝ :=
  ratioAt cert.corrected_weights k.val

/-- Each node index receives the sum of its masses across the submitted groups.
Equal values at different indices each contribute their mass to that value. -/
def nodeMass (cert : grouped.GroupedCertificate) (j : Fin (nodeCount cert)) : ℝ :=
  ∑ k, correctedWeight cert k * localWeight cert k j

/-- The exact power moment at a submitted degree in a single group. -/
def pilotMoment (cert : grouped.GroupedCertificate) (k : Fin (degreeCount cert + 1))
    (i : Fin (degreeCount cert)) : ℝ :=
  ∑ j, localWeight cert k j * node cert j ^ degree cert i

/-- The Euler target evaluated at the submitted degree. -/
def targetMoment (gamma : Fraction) (cert : grouped.GroupedCertificate)
    (i : Fin (degreeCount cert)) : ℝ :=
  (1 + (fractionValue gamma : ℝ) * (degree cert i : ℝ))⁻¹

theorem node_eq (cert : grouped.GroupedCertificate) (j : Fin (nodeCount cert)) :
    node cert j = (ratioValue cert.nodes.val[j.val] : ℝ) := by
  simp [node, ratioAt]

private theorem local_index {cert : grouped.GroupedCertificate} (shape : GroupShape cert)
    (k : Fin (degreeCount cert + 1)) (j : Fin (nodeCount cert)) :
    k.val * nodeCount cert + j.val < cert.local_weights.val.length := by
  rw [shape.local_length]
  calc
    _ < k.val * nodeCount cert + nodeCount cert := Nat.add_lt_add_left j.isLt _
    _ = (k.val + 1) * nodeCount cert := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ k.isLt

theorem localWeight_eq {cert : grouped.GroupedCertificate} (shape : GroupShape cert)
    (k : Fin (degreeCount cert + 1)) (j : Fin (nodeCount cert)) :
    localWeight cert k j =
      (ratioValue (getElem cert.local_weights.val (k.val * nodeCount cert + j.val) (local_index shape k j)) : ℝ) := by
  simp [localWeight, localAt, ratioAt, List.getElem?_eq_getElem (local_index shape k j)]

theorem correctedWeight_eq {cert : grouped.GroupedCertificate} (shape : GroupShape cert)
    (k : Fin (degreeCount cert + 1)) :
    correctedWeight cert k =
      (ratioValue (getElem cert.corrected_weights.val k.val (by rw [shape.corrected_length]; exact k.isLt)) : ℝ) := by
  have inside : k.val < cert.corrected_weights.val.length := by rw [shape.corrected_length]; exact k.isLt
  simp [correctedWeight, ratioAt, List.getElem?_eq_getElem inside]

/-- The index-preserving law of the submitted certificate. -/
structure GroupedLaw (gamma span : Fraction) (cert : grouped.GroupedCertificate) : Prop where
  shape : GroupShape cert
  gamma_pos : 0 < (fractionValue gamma : ℝ)
  span_pos : 0 < (fractionValue span : ℝ)
  support : ∀ j, node cert j ∈ Set.Icc (Real.exp (-(fractionValue span : ℝ))) 1
  local_nonneg : ∀ k j, 0 ≤ localWeight cert k j
  local_sum : ∀ k, ∑ j, localWeight cert k j = 1
  corrected_pos : ∀ k, 0 < correctedWeight cert k
  corrected_sum : ∑ k, correctedWeight cert k = 1
  used : ∀ j, ∃ k, 0 < localWeight cert k j
  moments : ∀ i, ∑ k, correctedWeight cert k * pilotMoment cert k i = targetMoment gamma cert i
  box : GroupBox (targetMoment gamma cert) (pilotMoment cert) (ratioValue cert.scale : ℝ)
    (ratioValue cert.tolerance : ℝ)

variable {gamma span : Fraction} {cert : grouped.GroupedCertificate}

theorem GroupedLaw.nodeMass_nonneg (law : GroupedLaw gamma span cert) (j : Fin (nodeCount cert)) :
    0 ≤ nodeMass cert j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (law.corrected_pos k).le (law.local_nonneg k j)

theorem GroupedLaw.nodeMass_pos (law : GroupedLaw gamma span cert) (j : Fin (nodeCount cert)) :
    0 < nodeMass cert j := by
  obtain ⟨k, present⟩ := law.used j
  exact Finset.sum_pos' (fun k _ => mul_nonneg (law.corrected_pos k).le (law.local_nonneg k j))
    ⟨k, Finset.mem_univ _, mul_pos (law.corrected_pos k) present⟩

theorem GroupedLaw.nodeMass_sum (law : GroupedLaw gamma span cert) : ∑ j, nodeMass cert j = 1 := by
  unfold nodeMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, law.local_sum, mul_one]
  exact law.corrected_sum

theorem GroupedLaw.nodeMass_moment (law : GroupedLaw gamma span cert) (i : Fin (degreeCount cert)) :
    (∑ j, nodeMass cert j * node cert j ^ degree cert i) =
      (1 + (fractionValue gamma : ℝ) * (degree cert i : ℝ))⁻¹ := by
  simp only [nodeMass, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, pilotMoment, targetMoment] using law.moments i

/-- The submitted corrected weights are the unique normalized solution of the
pilot moment equations. -/
theorem GroupedLaw.corrected_unique (law : GroupedLaw gamma span cert) :
    correctedWeight cert = Max.BackwardEulerGroupedMoments.correctedWeight (pilotMoment cert)
      (ratioValue cert.scale : ℝ) (targetMoment gamma cert) :=
  law.box.corrected_unique _ _ law.corrected_sum law.moments

private theorem node_test_passed {S A : Type} {b : Bool} {good : Result (ControlFlow S (Checked A))}
    {flow : ControlFlow S (Checked A)} (passes : accepted succeeded flow)
    (run : (if b then good else ok (done (.Err .InvalidCertificate))) = ok flow) :
    b = true ∧ good = ok flow := by
  refine passed_test ?_ run
  intro reject
  cases reject
  exact passes

private theorem check_nodes_loop_spec {nodes : Slice Ratio} {lower one : Fraction}
    (lowerValid : fractionValid lower) (oneValid : fractionValid one) (oneValue : fractionValue one = 1)
    (run : grouped.check_nodes_loop nodes lower one 0#usize = ok (.Ok ())) :
    ∀ j < nodes.val.length, 0 < ratioAt nodes j ∧ ratioAt nodes j ≤ 1 ∧ 1 ≤ ratioAt nodes j * fractionValue lower := by
  unfold grouped.check_nodes_loop at run
  let good := fun j : ℕ => 0 < ratioAt nodes j ∧ ratioAt nodes j ≤ 1 ∧ 1 ≤ ratioAt nodes j * fractionValue lower
  let inv := fun k : Usize => ∀ j < k.val, good j
  let post := fun _ : Checked Unit => ∀ j < nodes.val.length, good j
  change post (.Ok ())
  refine loop_scan _ UScalar.val nodes.val.length inv succeeded post (fun _ => .Ok ()) ?_ ?_ ?_
    (by simp) (by simp [inv]) run trivial
  · intro k flow inside ih step passes
    have hloop := (below_slice nodes k).mpr inside
    simp only [grouped.check_nodes_loop.body, if_pos hloop] at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    obtain ⟨_ | value, valueRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨isZero, zeroRun, step⟩ := bind_ok_iff.mp step
    cases isZero
    case true =>
      simp only [if_true] at step
      cases step
      exact passes.elim
    simp only [Bool.false_eq_true, if_false] at step
    obtain ⟨leOne, leOneRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨leOneTrue, step⟩ := node_test_passed passes step
    obtain ⟨_ | product, mulRun, step⟩ := bind_ok_iff.mp step
    · cases step
      exact passes.elim
    obtain ⟨geOne, geOneRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨geOneTrue, step⟩ := node_test_passed passes step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨valid, valueEq⟩ := new_spec valueRun
    obtain ⟨productValid, productValue⟩ := mul_spec valid lowerValid mulRun
    have atSlot := valueEq.trans (ratioAt_read read).symm
    have positive := fractionValue_pos_of_is_zero_false valid zeroRun
    have upper := (le_spec valid oneValid leOneRun).mp leOneTrue
    have lower := (le_spec oneValid productValid geOneRun).mp geOneTrue
    have advance := next_value inc
    refine ⟨_, rfl, advance, ?_⟩
    intro j hj
    by_cases prior : j < k.val
    · exact ih j prior
    · have eq : j = k.val := by omega
      simpa only [good, eq, atSlot, oneValue, productValue] using And.intro positive (And.intro upper lower)
  · intro k last
    have outside := (below_slice nodes k).not.mpr (Nat.not_lt.mpr last)
    simp only [grouped.check_nodes_loop.body, if_neg outside]
  · intro k last ih
    simpa only [inv, post, last] using ih

private theorem check_nodes_support (spanValid : fractionValid span)
    (run : grouped.check_nodes span cert = ok (.Ok ())) :
    ∀ j, node cert j ∈ Set.Icc (Real.exp (-(fractionValue span : ℝ))) 1 := by
  unfold grouped.check_nodes at run
  obtain ⟨_ | lower, taylorRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨lowerValid, _, taylorBound⟩ := taylor_lower_spec spanValid taylorRun
  obtain ⟨oneValid, oneValue'⟩ := whole_spec oneRun
  have oneValue : fractionValue one = 1 := by simpa using oneValue'
  have check := check_nodes_loop_spec lowerValid oneValid oneValue run
  intro j
  obtain ⟨positive, upper, product⟩ := check j.val j.isLt
  change Real.exp (-(fractionValue span : ℝ)) ≤ (ratioAt cert.nodes j.val : ℝ) ∧ (ratioAt cert.nodes j.val : ℝ) ≤ 1
  have nonneg : 0 ≤ (ratioAt cert.nodes j.val : ℝ) := by exact_mod_cast positive.le
  have productLower : (1 : ℝ) ≤ (ratioAt cert.nodes j.val : ℝ) * (fractionValue lower : ℝ) := by
    exact_mod_cast product
  refine ⟨?_, by exact_mod_cast upper⟩
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact productLower.trans (mul_le_mul_of_nonneg_left taylorBound nonneg)

private theorem pilot_cast (k : Fin (degreeCount cert + 1)) (i : Fin (degreeCount cert)) :
    (pilotAt cert k.val (degree cert i) : ℝ) = pilotMoment cert k i := by
  simp only [pilotAt, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, pilotMoment, localWeight, node]
  exact (Fin.sum_univ_eq_sum_range (fun j =>
    (localAt cert k.val j : ℝ) * (ratioAt cert.nodes j : ℝ) ^ degree cert i) (nodeCount cert)).symm

private theorem target_cast (i : Fin (degreeCount cert)) :
    (targetAt gamma (degree cert i) : ℝ) = targetMoment gamma cert i := by
  simp only [targetAt, targetMoment, Rat.cast_inv, Rat.cast_add, Rat.cast_mul, Rat.cast_one,
    Rat.cast_natCast]

private theorem center_cast (scale : Fraction) (k : Fin (degreeCount cert + 1)) (i : Fin (degreeCount cert)) :
    (centerAt (targetAt gamma (degree cert i)) (fractionValue scale) k.val i.val : ℝ) =
      nominalVertex (targetMoment gamma cert) (fractionValue scale : ℝ) k i := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [centerAt, Fin.val_zero, if_true, nominalVertex, Fin.cons_zero, Rat.cast_sub, target_cast]
  · by_cases same : j = i
    · subst j
      simp only [centerAt, Fin.val_succ, Nat.add_one_ne_zero, if_false, if_true, nominalVertex,
        Fin.cons_succ, Rat.cast_add, target_cast]
    · have different : j.val + 1 ≠ i.val + 1 := fun h => same (Fin.ext (Nat.add_right_cancel h))
      simp only [centerAt, Fin.val_succ, Nat.add_one_ne_zero, if_false, if_neg different, nominalVertex,
        Fin.cons_succ, if_neg same, add_zero, target_cast]

/-- Successful grouped checking certifies the submitted nodes, local masses,
corrected masses, exact moments, and pilot precision. -/
theorem check_grouped_spec (gammaValid : fractionValid gamma) (spanValid : fractionValid span)
    (run : grouped.check_grouped gamma span cert = ok (.Ok ())) : GroupedLaw gamma span cert := by
  unfold grouped.check_grouped at run
  obtain ⟨⟨⟩ | error, shapeRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  obtain ⟨gammaZero, gammaRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨gammaPassed, run⟩ := passed_guard run
  obtain ⟨spanZero, spanRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨spanPassed, run⟩ := passed_guard run
  obtain ⟨_ | scale, scaleRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨_ | tolerance, tolRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨scaleZero, scaleZeroRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨scalePassed, run⟩ := passed_guard run
  simp only [lift, bind_tc_ok] at run
  obtain ⟨left, leftRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨right, rightRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨width, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨factor, factorRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | scaledTolerance, scaledRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨precise, preciseRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨precisionPassed, run⟩ := passed_test (by intro impossible; cases impossible) run
  obtain ⟨⟨⟩ | error, nodesRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  obtain ⟨⟨⟩ | error, massesRun, momentsRun⟩ := bind_ok_iff.mp run
  swap
  · cases momentsRun
  have shape := check_group_shape_spec shapeRun
  have gammaPositive := fractionValue_pos_of_is_zero_false gammaValid (gammaRun.trans (congrArg ok (Bool.eq_false_iff.mpr gammaPassed)))
  have spanPositive := fractionValue_pos_of_is_zero_false spanValid (spanRun.trans (congrArg ok (Bool.eq_false_iff.mpr spanPassed)))
  obtain ⟨scaleValid, scaleValue⟩ := new_spec scaleRun
  obtain ⟨tolValid, tolValue⟩ := new_spec tolRun
  have scalePositive := fractionValue_pos_of_is_zero_false scaleValid
    (scaleZeroRun.trans (congrArg ok (Bool.eq_false_iff.mpr scalePassed)))
  have castCount : (UScalar.cast .U128 cert.degrees.len).val = degreeCount cert := by
    have fits : cert.degrees.len.val ≤ UScalar.max .U128 := by
      rw [Slice.len_val]
      exact shape.degree_bound.trans (by rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]; decide)
    have cast := UScalar.cast_inBounds_spec .U128 cert.degrees.len fits
    simpa only [lift, WP.spec_ok, Slice.len_val] using cast
  have widthNat : width.val = 32 * degreeCount cert * (degreeCount cert + 1) := by
    rw [scalar_mul_value widthRun, scalar_mul_value leftRun, scalar_add_value rightRun, castCount]
    rfl
  have widthRat : (width.val : ℚ) = 32 * (degreeCount cert : ℚ) * ((degreeCount cert : ℚ) + 1) := by
    exact_mod_cast widthNat
  obtain ⟨factorValid, factorValue⟩ := whole_spec factorRun
  obtain ⟨scaledValid, scaledValue⟩ := mul_spec tolValid factorValid scaledRun
  have preciseRat := (le_spec scaledValid scaleValid preciseRun).mp precisionPassed
  rw [scaledValue, factorValue, widthRat] at preciseRat
  have preciseReal : (fractionValue tolerance : ℝ) *
      (32 * (degreeCount cert : ℝ) * ((degreeCount cert : ℝ) + 1)) ≤ (fractionValue scale : ℝ) := by
    exact_mod_cast preciseRat
  have masses := check_masses_spec shape massesRun
  have momentChecks := check_moments_spec shape gammaValid scaleValid tolValid momentsRun
  refine ⟨shape, ?_, ?_, check_nodes_support spanValid nodesRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast gammaPositive
  · exact_mod_cast spanPositive
  · intro k j
    exact Rat.cast_nonneg.mpr (ratioAt_nonneg _ _)
  · intro k
    have mass := congrArg (fun x : ℚ => (x : ℝ)) (masses.local_sum k.val k.isLt)
    rw [Rat.cast_sum, ← Fin.sum_univ_eq_sum_range] at mass
    simpa only [Rat.cast_one, localWeight] using mass
  · intro k
    exact Rat.cast_pos.mpr (masses.corrected_pos k.val k.isLt)
  · have mass := congrArg (fun x : ℚ => (x : ℝ)) masses.corrected_sum
    rw [Rat.cast_sum, ← Fin.sum_univ_eq_sum_range] at mass
    simpa only [Rat.cast_one, correctedWeight] using mass
  · intro j
    obtain ⟨k, hk, used⟩ := masses.used j.val j.isLt
    exact ⟨⟨k, hk⟩, Rat.cast_pos.mpr used⟩
  · intro i
    have moment := congrArg (fun x : ℚ => (x : ℝ)) (momentChecks i).1
    rw [Rat.cast_sum, ← Fin.sum_univ_eq_sum_range] at moment
    simpa only [Rat.cast_mul, pilot_cast, target_cast, correctedWeight] using moment
  · refine ⟨shape.degree_pos, ?_, ?_, ?_, ?_⟩
    · rw [← scaleValue]
      exact_mod_cast scalePositive
    · rw [← tolValue]
      exact_mod_cast fractionValue_nonneg tolerance
    · rw [← scaleValue, ← tolValue]
      have countPos : (0 : ℝ) < degreeCount cert := Nat.cast_pos.mpr shape.degree_pos
      exact (le_div_iff₀ (by positivity)).mpr preciseReal
    · intro k i
      have box := (momentChecks i).2 k.val k.isLt
      have castBox : |(pilotAt cert k.val (degree cert i) : ℝ) -
          (centerAt (targetAt gamma (degree cert i)) (fractionValue scale) k.val i.val : ℝ)| ≤
          (fractionValue tolerance : ℝ) := by exact_mod_cast box
      rw [pilot_cast, center_cast] at castBox
      simpa only [scaleValue, tolValue] using castBox

/-- Grouping equal node values adds their masses and preserves every weighted sum. -/
theorem sum_nodeMass_by_value (cert : grouped.GroupedCertificate) (f : ℝ → ℝ) :
    (∑ x ∈ Finset.univ.image (node cert), (∑ j with node cert j = x, nodeMass cert j) * f x) =
      ∑ j, nodeMass cert j * f (node cert j) := by
  classical
  have fibers := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image (node cert))
    (g := node cert) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fun j => nodeMass cert j * f (node cert j))
  rw [← fibers]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

/-- info: 'Max.BackwardEulerWindowGrouped.check_grouped_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grouped_spec

end

end Max.BackwardEulerWindowGrouped
