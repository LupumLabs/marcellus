import Navier.Arithmetic.IntegerGramReserve
import Navier.CyclicTail.WeightedSquare

/-! Integer Gram residual test for the finite sectors of the direct certificate. -/

namespace Navier.CyclicTail

set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scale of the Gram product is 2^80. Entry rounding at 2^48
costs at most 2^31 per entry in those units. -/
structure DirectGram (A : ι → ι → ℝ) (M Z : ι → ι → ℤ) : Prop where
  symmetric : ∀ i j, A i j = A j i
  rounding : ∀ i j, |2 ^ 80 * A i j - 2 ^ 32 * (M i j : ℝ)| ≤ 2 ^ 31
  residual : ∀ i, (∑ j, |2 ^ 32 * M i j - (∑ k, Z i k * Z j k) -
    (if i = j then 2 ^ 56 else 0)|) + (Fintype.card ι : ℤ) * 2 ^ 31 ≤ 2 ^ 56

/-- Relabeling rows and factor columns preserves the entire residual budget. -/
theorem DirectGram.reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ι → ι → ℝ} {M Z : ι → ι → ℤ}
    (h : DirectGram A M Z) (e : κ ≃ ι) :
    DirectGram (fun i j => A (e i) (e j)) (fun i j => M (e i) (e j))
      (fun i j => Z (e i) (e j)) := by
  refine ⟨fun i j => h.symmetric _ _, fun i j => h.rounding _ _, fun i => ?_⟩
  exact (Arithmetic.IntegerGram.charge_reindex (2 ^ 32) (2 ^ 56) (2 ^ 31) M Z e e i).trans_le
    (h.residual (e i))

namespace DirectGram

variable {A : ι → ι → ℝ} {M Z : ι → ι → ℤ}

/-- No rank or conditioning hypothesis on the proposed factor. -/
theorem nonneg (h : DirectGram A M Z) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  have bound := Arithmetic.IntegerGram.lower_of_charge
    (unit := 2 ^ 32) (reserve := 2 ^ 56) (error := 2 ^ 31) (floor := 0)
    (scale := 2 ^ 80) (M := M) (Z := Z) h.symmetric
    (by simpa only [Int.cast_pow, Int.cast_ofNat] using h.rounding) (fun i => by rw [add_zero]; exact h.residual i) x
  rw [Int.cast_zero, zero_mul] at bound
  exact nonneg_of_mul_nonneg_right bound (by norm_num)

end DirectGram
end
end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.DirectGram.nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.DirectGram.nonneg

/-- info: 'Navier.CyclicTail.DirectGram.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.DirectGram.reindex
