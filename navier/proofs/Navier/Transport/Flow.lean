import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact conservative cyclic flows. Exposures include rate and duration. -/

namespace Navier.Transport

open scoped NNReal

structure Exposure where
  right : ℝ≥0
  left : ℝ≥0

def Exposure.add (first second : Exposure) : Exposure :=
  ⟨first.right + second.right, first.left + second.left⟩

def Exposure.ofRates (right left duration : ℝ≥0) : Exposure :=
  ⟨duration * right, duration * left⟩

noncomputable section

abbrev State (cells : Nat) := Fin cells → ℝ

theorem exponential_add {cells : Nat} (first second : State cells →L[ℝ] State cells)
    (commute : Commute first second) :
    NormedSpace.exp (first + second) = NormedSpace.exp first * NormedSpace.exp second :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) commute
    ((NormedSpace.expSeries_radius_eq_top ℝ (State cells →L[ℝ] State cells)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (State cells →L[ℝ] State cells)).symm ▸ edist_lt_top _ _)

theorem exponential_nonnegative {cells : Nat} (operator : State cells →L[ℝ] State cells)
    (positive : ∀ q, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ operator q i)
    (q : State cells) (nonnegative : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ (NormedSpace.exp operator) q i := by
  have powers : ∀ k : Nat, ∀ i, 0 ≤ (operator ^ k) q i := by
    intro k
    induction k with
    | zero => exact nonnegative
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact positive _ ih
  intro i
  let evaluation := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℝ (State cells) q)
  rw [NormedSpace.exp_eq_tsum ℝ]
  change 0 ≤ evaluation (∑' k : Nat, ((k.factorial : ℝ)⁻¹) • operator ^ k)
  rw [evaluation.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  apply tsum_nonneg
  intro k
  change 0 ≤ (k.factorial : ℝ)⁻¹ * (operator ^ k) q i
  exact mul_nonneg (by positivity) (powers k i)

theorem exponential_fixed {cells : Nat} (operator : State cells →L[ℝ] State cells)
    (q : State cells) (stationary : operator q = 0) :
    (NormedSpace.exp operator) q = q := by
  have powers : ∀ k : Nat, (operator ^ (k + 1)) q = 0 := by
    intro k
    rw [pow_succ, mul_apply_eq_comp, stationary, map_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (ContinuousLinearMap.apply ℝ (State cells) q)
    (∑' k : Nat, ((k.factorial : ℝ)⁻¹) • operator ^ k) = q
  rw [(ContinuousLinearMap.apply ℝ (State cells) q).map_tsum
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  rw [tsum_eq_single 0]
  · simp
  · intro k nonzero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    simp [powers]

def massMap (cells : Nat) : State cells →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun q := ∑ i, q i
    map_add' q r := by simp [Finset.sum_add_distrib]
    map_smul' c q := by simp [Finset.mul_sum] }

theorem exponential_preserves {cells : Nat} (operator : State cells →L[ℝ] State cells)
    (observe : State cells →L[ℝ] ℝ) (q : State cells)
    (annihilates : ∀ r, observe (operator r) = 0) :
    observe ((NormedSpace.exp operator) q) = observe q := by
  let evaluation := observe.comp (ContinuousLinearMap.apply ℝ (State cells) q)
  have powers : ∀ k : Nat, evaluation (operator ^ (k + 1)) = 0 := by
    intro k
    change observe ((operator ^ (k + 1)) q) = 0
    rw [pow_succ', mul_apply_eq_comp, annihilates]
  rw [NormedSpace.exp_eq_tsum ℝ]
  change evaluation (∑' k : Nat, ((k.factorial : ℝ)⁻¹) • operator ^ k) = observe q
  rw [evaluation.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) operator)]
  rw [tsum_eq_single 0]
  · simp [evaluation]
  · intro k nonzero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    rw [map_smul, powers]
    simp

def Exposure.exponent (exposure : Exposure) (cells : Nat) : State cells →L[ℝ] State cells :=
  LinearMap.toContinuousLinearMap {
    toFun q i := (exposure.right : ℝ) * q ((finRotate cells).symm i) +
      (exposure.left : ℝ) * q (finRotate cells i) -
      ((exposure.right : ℝ) + exposure.left) * q i
    map_add' q r := by ext i; dsimp; ring
    map_smul' c q := by ext i; dsimp; ring }

theorem Exposure.exponent_apply (exposure : Exposure) (cells : Nat) (q : State cells) (i : Fin cells) :
    exposure.exponent cells q i = (exposure.right : ℝ) * q ((finRotate cells).symm i) +
      (exposure.left : ℝ) * q (finRotate cells i) -
      ((exposure.right : ℝ) + exposure.left) * q i := rfl

theorem Exposure.exponent_mass (exposure : Exposure) (cells : Nat) (q : State cells) :
    ∑ i, exposure.exponent cells q i = 0 := by
  simp only [exponent_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Equiv.sum_comp]
  ring

theorem Exposure.exponent_constant (exposure : Exposure) (cells : Nat) (value : ℝ) :
    exposure.exponent cells (fun _ => value) = 0 := by
  ext i
  simp only [exponent_apply, Pi.zero_apply]
  ring

theorem Exposure.exponent_add (first second : Exposure) (cells : Nat) :
    (first.add second).exponent cells = first.exponent cells + second.exponent cells := by
  ext q i
  change (first.add second).exponent cells q i = first.exponent cells q i + second.exponent cells q i
  simp only [exponent_apply, add, NNReal.coe_add]
  ring

theorem Exposure.exponent_commute (first second : Exposure) (cells : Nat) :
    Commute (first.exponent cells) (second.exponent cells) := by
  ext q i
  simp only [mul_apply_eq_comp, exponent_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  ring

def Exposure.flow (exposure : Exposure) (cells : Nat) : State cells →L[ℝ] State cells :=
  NormedSpace.exp (exposure.exponent cells)

theorem Exposure.flow_zero (cells : Nat) : (Exposure.mk 0 0).flow cells = 1 := by
  have zero : (Exposure.mk 0 0).exponent cells = 0 := by ext q i; simp [exponent_apply]
  simp [flow, zero]

theorem Exposure.flow_add (first second : Exposure) (cells : Nat) :
    (first.add second).flow cells = second.flow cells * first.flow cells := by
  rw [flow, first.exponent_add second]
  rw [add_comm, exponential_add _ _ (second.exponent_commute first cells)]
  rfl

theorem Exposure.flow_constant (exposure : Exposure) (cells : Nat) (value : ℝ) :
    exposure.flow cells (fun _ => value) = fun _ => value :=
  exponential_fixed _ _ (exposure.exponent_constant cells value)

theorem Exposure.flow_mass (exposure : Exposure) (cells : Nat) (q : State cells) :
    ∑ i, exposure.flow cells q i = ∑ i, q i :=
  exponential_preserves _ (massMap cells) q (exposure.exponent_mass cells)

theorem Exposure.flow_nonnegative (exposure : Exposure) (cells : Nat) (q : State cells)
    (nonnegative : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ exposure.flow cells q i := by
  let outgoing : ℝ := exposure.right + exposure.left
  let incoming := exposure.exponent cells + outgoing • 1
  have positive (r : State cells) (admitted : ∀ i, 0 ≤ r i) : ∀ i, 0 ≤ incoming r i := by
    intro i
    change 0 ≤ exposure.exponent cells r i + outgoing * r i
    rw [exposure.exponent_apply]
    dsimp [outgoing]
    rw [sub_add_cancel]
    exact add_nonneg (mul_nonneg exposure.right.property (admitted ((finRotate cells).symm i)))
      (mul_nonneg exposure.left.property (admitted (finRotate cells i)))
  have exponent : exposure.exponent cells = (-outgoing) • 1 + incoming := by
    dsimp [incoming]
    module
  have commute : Commute ((-outgoing) • (1 : State cells →L[ℝ] State cells)) incoming :=
    (Commute.one_left incoming).smul_left _
  have scalar : NormedSpace.exp ((-outgoing) • (1 : State cells →L[ℝ] State cells)) =
      Real.exp (-outgoing) • (1 : State cells →L[ℝ] State cells) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := State cells →L[ℝ] State cells) (-outgoing)).symm
  intro i
  rw [flow, exponent, exponential_add _ _ commute, scalar, smul_mul_assoc, one_mul]
  exact mul_nonneg (Real.exp_pos _).le (exponential_nonnegative incoming positive q nonnegative i)

theorem Exposure.flow_monotone (exposure : Exposure) (cells : Nat)
    {q r : State cells} (below : ∀ i, q i ≤ r i) :
    ∀ i, exposure.flow cells q i ≤ exposure.flow cells r i := by
  have nonnegative := exposure.flow_nonnegative cells (r - q) (fun i => sub_nonneg.mpr (below i))
  simpa only [map_sub, Pi.sub_apply, sub_nonneg] using nonnegative

theorem Exposure.flow_abs (exposure : Exposure) (cells : Nat) (q : State cells) :
    ∀ i, |exposure.flow cells q i| ≤ exposure.flow cells (fun j => |q j|) i := by
  have upper := exposure.flow_monotone cells (fun i => le_abs_self (q i))
  have lower := exposure.flow_monotone cells (q := -q) (r := fun j => |q j|)
    (fun i => neg_le_abs (q i))
  intro i
  apply abs_le.mpr
  constructor
  · have bound := lower i
    simp only [map_neg, Pi.neg_apply] at bound
    exact neg_le.mp bound
  · exact upper i

theorem Exposure.flow_contracts (exposure : Exposure) (cells : Nat) (q : State cells) :
    ∑ i, |exposure.flow cells q i| ≤ ∑ i, |q i| := by
  exact (Finset.sum_le_sum (fun i _ => exposure.flow_abs cells q i)).trans_eq
    (exposure.flow_mass cells (fun i => |q i|))

theorem Exposure.flow_bounded (exposure : Exposure) (cells : Nat) (q : State cells)
    (bound : ℝ) (bounded : ∀ i, |q i| ≤ bound) :
    ∀ i, |exposure.flow cells q i| ≤ bound := by
  have upper := exposure.flow_monotone cells (fun i => (abs_le.mp (bounded i)).2)
  have lower := exposure.flow_monotone cells (fun i => (abs_le.mp (bounded i)).1)
  rw [exposure.flow_constant cells bound] at upper
  rw [exposure.flow_constant cells (-bound)] at lower
  intro i
  exact abs_le.mpr ⟨lower i, upper i⟩

end
end Navier.Transport

/-- info: 'Navier.Transport.Exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure


/-- info: 'Navier.Transport.Exposure.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.add


/-- info: 'Navier.Transport.Exposure.ofRates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.ofRates


/-- info: 'Navier.Transport.exponential_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.exponential_add


/-- info: 'Navier.Transport.exponential_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.exponential_nonnegative


/-- info: 'Navier.Transport.exponential_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.exponential_fixed


/-- info: 'Navier.Transport.massMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.massMap


/-- info: 'Navier.Transport.exponential_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.exponential_preserves


/-- info: 'Navier.Transport.Exposure.exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.exponent


/-- info: 'Navier.Transport.Exposure.exponent_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.exponent_apply


/-- info: 'Navier.Transport.Exposure.exponent_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.exponent_mass


/-- info: 'Navier.Transport.Exposure.exponent_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.exponent_constant


/-- info: 'Navier.Transport.Exposure.exponent_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.exponent_add


/-- info: 'Navier.Transport.Exposure.exponent_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.exponent_commute


/-- info: 'Navier.Transport.Exposure.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow


/-- info: 'Navier.Transport.Exposure.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_zero


/-- info: 'Navier.Transport.Exposure.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_add


/-- info: 'Navier.Transport.Exposure.flow_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_constant


/-- info: 'Navier.Transport.Exposure.flow_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_mass


/-- info: 'Navier.Transport.Exposure.flow_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_nonnegative


/-- info: 'Navier.Transport.Exposure.flow_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_monotone


/-- info: 'Navier.Transport.Exposure.flow_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_abs


/-- info: 'Navier.Transport.Exposure.flow_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_contracts


/-- info: 'Navier.Transport.Exposure.flow_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_bounded
