import Navier.Transport.Flow

/-! A finite probability kernel for the exact cyclic flow. -/

namespace Navier.Transport

noncomputable section

variable {cells : Nat}

def shift (offset : Fin cells) : State cells →L[ℝ] State cells :=
  LinearMap.toContinuousLinearMap {
    toFun q i := q (i - offset)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem shift_apply (offset : Fin cells) (q : State cells) (i : Fin cells) :
    shift offset q i = q (i - offset) := rfl

variable [NeZero cells]

theorem Exposure.flow_shift (exposure : Exposure) (offset : Fin cells) (q : State cells) :
    exposure.flow cells (shift offset q) = shift offset (exposure.flow cells q) := by
  have commute : Commute (shift offset) (exposure.exponent cells) := by
    ext q i
    simp only [mul_apply_eq_comp, shift_apply, Exposure.exponent_apply,
      finRotate_apply, finRotate_symm_apply]
    have previous : i - offset - 1 = i - 1 - offset := by abel
    have next : i - offset + 1 = i + 1 - offset := by abel
    rw [previous, next]
  exact (congrArg (fun operator : State cells →L[ℝ] State cells => operator q)
    commute.exp_right.eq).symm

def Exposure.kernel (exposure : Exposure) (cells : Nat) [NeZero cells] : State cells :=
  exposure.flow cells (Pi.single 0 1)

theorem Exposure.kernel_nonnegative (exposure : Exposure) (i : Fin cells) :
    0 ≤ exposure.kernel cells i :=
  exposure.flow_nonnegative cells _ (by intro j; simp [Pi.single_apply]; positivity) i

theorem Exposure.kernel_mass (exposure : Exposure) :
    ∑ i, exposure.kernel cells i = 1 := by
  rw [kernel, exposure.flow_mass]
  simp [Pi.single_apply]

theorem Exposure.flow_convolution (exposure : Exposure) (q : State cells) (i : Fin cells) :
    exposure.flow cells q i = ∑ j, q j * exposure.kernel cells (i - j) := by
  have expansion : q = ∑ j : Fin cells, q j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have impulse (j : Fin cells) : Pi.single j (1 : ℝ) = shift j (Pi.single 0 1) := by
    ext k
    simp [shift, Pi.single_apply, sub_eq_zero, eq_comm]
  conv_lhs => rw [expansion]
  rw [map_sum]
  simp only [ContinuousLinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [impulse, exposure.flow_shift]
  rfl

theorem Exposure.flow_readout (exposure : Exposure) (q values : State cells) :
    ∑ i, values i * exposure.flow cells q i =
      ∑ j, (∑ k, exposure.kernel cells k * values (j + k)) * q j := by
  simp_rw [exposure.flow_convolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun i => values i * (q j * exposure.kernel cells (i - j)))]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end Navier.Transport

/-- info: 'Navier.Transport.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.shift

/-- info: 'Navier.Transport.shift_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.shift_apply

/-- info: 'Navier.Transport.Exposure.flow_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_shift

/-- info: 'Navier.Transport.Exposure.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.kernel

/-- info: 'Navier.Transport.Exposure.kernel_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.kernel_nonnegative

/-- info: 'Navier.Transport.Exposure.kernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.kernel_mass

/-- info: 'Navier.Transport.Exposure.flow_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_convolution

/-- info: 'Navier.Transport.Exposure.flow_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Exposure.flow_readout
