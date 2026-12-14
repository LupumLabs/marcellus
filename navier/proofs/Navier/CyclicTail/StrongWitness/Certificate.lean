import Navier.Arithmetic.IntegerGramExact
import Navier.CyclicTail.StrongWitness.Local
import Navier.CyclicTail.Amplitude

/-! The eight finite Gram tests suffice for every signed amplitude through twenty. -/

namespace Navier.CyclicTail.Lattice.StrongTest.Witness

open Five

set_option autoImplicit false

/-- Only near pairs require evaluating the signed local stencil. -/
noncomputable def localEntry (b : Bool) (σ : Sector) (u v : ↥(keys σ)) : ℝ :=
  if 2 < distance u.val.1 v.val.1 then 0
  else (mult u.val.1 : ℝ) * mult v.val.1 / 8 *
    ∑ f : Sector, amp σ f v.val * localKernel b u.val (reflect f v.val)

theorem localEntry_eq (b : Bool) (σ : Sector) (u v : ↥(keys σ)) :
    localEntry b σ u v = entry b σ u.val v.val := by
  have hu := ((mem_keys σ _).mp u.property).1
  have hv := ((mem_keys σ _).mp v.property).1
  unfold localEntry
  split
  · exact (entry_far b σ hu hv (by assumption)).symm
  · exact (entry_local b σ hu hv).symm

/-- Both matrices use the full set of valid keys. Arbitrary row labels cannot
skip a key or give two indices to the same signed column. -/
def Certified (b : Bool) (σ : Sector) : Prop :=
  ∃ M Z : ↥(keys σ) → ↥(keys σ) → ℤ,
    DirectGram (localEntry b σ) M Z

/-- Each column outside the two-step stencil saves 2^(-49) of the
row's rounding allowance. This holds even at equality in the integer test. -/
theorem Certified.floor_of_distance {b : Bool} {σ : Sector} (h : Certified b σ)
    (x : ↥(keys σ) → ℝ) :
    (∑ u, ((Finset.univ.filter fun v : ↥(keys σ) =>
      2 < distance u.val.1 v.val.1).card : ℝ) / 2 ^ 49 * x u ^ 2) ≤
      ∑ u, ∑ v, localEntry b σ u v * x u * x v := by
  obtain ⟨M, Z, gram⟩ := h
  let far := fun u : ↥(keys σ) =>
    Finset.univ.filter fun v : ↥(keys σ) => 2 < distance u.val.1 v.val.1
  have vanish (u : ↥(keys σ)) (v : ↥(keys σ)) (hv : v ∈ far u) : localEntry b σ u v = 0 :=
    if_pos (Finset.mem_filter.mp hv).2
  have bound := Arithmetic.IntegerGram.lower_of_zeros
    (unit := 2 ^ 32) (reserve := 2 ^ 56) (error := 2 ^ 31)
    (scale := 2 ^ 80) (M := M) (Z := Z) far vanish (by norm_num) gram.symmetric
    (by simpa only [Int.cast_pow, Int.cast_ofNat] using gram.rounding) gram.residual x
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 ^ 80 by norm_num)).mp
  refine le_trans ?_ bound
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
  simp only [far, Int.cast_pow, Int.cast_ofNat]
  ring

theorem Certified.positive {b : Bool} {σ : Sector} (h : Certified b σ) : Positive b σ := by
  refine (signedForm b).positive_of_keys σ fun x => ?_
  have pos := (Finset.sum_nonneg fun _ _ => by positivity).trans (h.floor_of_distance x)
  simp only [localEntry_eq] at pos
  exact pos

/-- The same test operator works for all amplitudes and both directed crossings. -/
theorem inverse_of_factors (checks : ∀ b σ, representative σ → Certified b σ)
    {a : ℝ} (ha : |a| ≤ 20) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude a ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 1000000 / 245199 := by
  obtain ⟨_, h⟩ := record fun b σ hr => (checks b σ hr).positive
  exact h.uniform_inverse ha

end Navier.CyclicTail.Lattice.StrongTest.Witness

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.inverse_of_factors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.inverse_of_factors

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Witness.Certified.floor_of_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Witness.Certified.floor_of_distance
