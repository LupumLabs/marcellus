import Max.Arithmetic.PerturbedInterpolationDeterminant
import Max.Arithmetic.InterpolationDegreeWeight
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Localization.FractionRing

/-! # Divisibility for one column per degree

The determinant expansion already available for graded columns specializes to
the one-variable case. Independent selections cannot repeat a degree. Thus the
full target is the triangular number even for a perturbed matrix, at every
precision at least the last rank increment.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrade

open Max.Arithmetic.InterpolationDegreeWeight
open Max.Arithmetic.PerturbedInterpolationDeterminant

set_option autoImplicit false
noncomputable section

def triangle (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, i

theorem twice (n : ℕ) : 2 * triangle n = n * (n - 1) := by
  rw [mul_comm, triangle, Finset.sum_range_id_mul_two]

theorem full (n : ℕ) : weight id (n - 1) n = triangle n := by
  cases n with
  | zero => simp [weight, triangle]
  | succ n =>
    rw [weight, Nat.succ_sub_one, triangle, Finset.sum_range_succ', add_zero,
      ← Finset.sum_range_reflect (fun i : ℕ => i + 1)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have h := Finset.mem_range.mp hd
    dsimp only [id]
    omega

variable {D V : ℕ}

theorem selected {ι : Type*} [Fintype ι] (pick : ι → Fin V) (h : Function.Injective pick) :
    weight id D (Fintype.card ι) ≤ ∑ i, (pick i).val := by
  apply weight_le_sum
  intro d
  let A := Finset.univ.filter fun i => (pick i).val < d
  have inj : Function.Injective (fun i => (pick i).val) := Fin.val_injective.comp h
  have sub : A.image (fun i => (pick i).val) ⊆ Finset.range d := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at card
  exact card

/-- The entries have a common list of column vectors, one per degree, and
arbitrary perturbations divisible by the required power. -/
theorem graded {R : Type*} [CommRing R] [IsDomain R] {I : Type*}
    [Fintype I] [DecidableEq I] (t : R) (v : Fin V → I → R) (scale : I → Fin V → R)
    (err : I → I → R) (hV : Fintype.card I - 1 ≤ V) :
    t ^ triangle (Fintype.card I) ∣ (Matrix.of fun i j =>
      (∑ k, t ^ k.val * scale j k * v k i) + t ^ V * err j i).det := by
  rw [← full]
  apply pow_dvd_det_of_graded_columns (algebraMap R (FractionRing R))
    (IsFractionRing.injective _ _) t Fin.val v id scale err V _ (weight id (Fintype.card I - 1))
  · intro ι _ pick hind
    apply selected pick
    exact fun i j e => hind.injective (by rw [e])
  exact fun k hk => weight_cutoff _ _ _ _ k hk hV

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneGrade
