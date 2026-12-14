import Navier.Grid3.VortexStretching.Counterexamples
import Navier.Grid3.VortexStretching.Omission

/-! Exact recovery of the omitted signed mean in the checkerboard family
from its two parity blocks and the retained field's curl second moments. -/

namespace Navier.Grid3.VortexStretching.ParityRecovery

open FaceTable Counterexamples Finset

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def evenParity (p : Point) : Bool :=
  (p.1.val % 2 == 0) == (p.2.1.val % 2 == 0)

/-- The two blocks are the even and odd horizontal coordinate sums. -/
def parityBlock (cell : Cells layout) : Bool :=
  evenParity (Coordinates.decode layout admitted cell)

private theorem parityBlock_at (p : Point) : parityBlock (cellAt p) = evenParity p := by
  rw [parityBlock, Coordinates.decode_flatten]

private theorem parity_sign (p : Point) : (if parityBlock (cellAt p) then 1 else -1 : ℝ) = checker p := by
  rw [parityBlock_at]
  by_cases evenX : p.1.val % 2 = 0 <;> by_cases evenY : p.2.1.val % 2 = 0 <;>
    simp [evenParity, checker, alternating, evenX, evenY]

def parityStrain (amplitude : ℝ) (i j : Fin 3) (even : Bool) : ℝ :=
  let q : ℝ := if even then 1 else -1
  match i.val, j.val with
  | 0, 0 => 2 * amplitude * q
  | 1, 1 => -2 * amplitude * q
  | _, _ => 0

private def discarded (amplitude : ℝ) : Faces layout → ℝ := velocity amplitude - velocity 0

private theorem retained_add_discarded (amplitude : ℝ) : velocity 0 + discarded amplitude = velocity amplitude := by
  funext face
  simp only [discarded, Pi.add_apply, Pi.sub_apply]
  ring

private theorem discarded_curl_zero (amplitude : ℝ) (i : Fin 3) (cell : Cells layout) :
    centeredCurl layout admitted unitSpacing (discarded amplitude) i cell = 0 := by
  have linear := centeredCurl_add layout admitted unitSpacing (velocity 0) (discarded amplitude) i cell
  rw [retained_add_discarded, centeredCurl_velocity_eq amplitude 0] at linear
  linarith only [linear]

private theorem discarded_strain_eq_parityStrain (amplitude : ℝ) (i j : Fin 3) (cell : Cells layout) :
    centeredStrain layout admitted unitSpacing (discarded amplitude) i j cell =
      parityStrain amplitude i j (parityBlock cell) := by
  rw [← Coordinates.flatten_decode layout admitted cell]
  generalize Coordinates.decode layout admitted cell = p
  have gradient (i j : Fin 3) :
      centeredGradient layout admitted unitSpacing (discarded amplitude) i j (cellAt p) =
        gradientProfile amplitude i j p - gradientProfile 0 i j p := by
    have linear := centeredGradient_add layout admitted unitSpacing (velocity 0) (discarded amplitude) i j (cellAt p)
    rw [retained_add_discarded, centeredGradient_at, centeredGradient_at] at linear
    linarith only [linear]
  fin_cases i <;> fin_cases j <;>
    simp only [centeredStrain, gradient, gradientProfile, parityStrain, parity_sign] <;> ring

/-- Unnormalized diagonal second moments of the retained centered curl. -/
def parityCurlMoment (even : Bool) (i : Fin 3) : ℝ :=
  ∑ cell ∈ univ with parityBlock cell = even, centeredCurl layout admitted unitSpacing (velocity 0) i cell ^ 2

theorem parityCurlMoment_eq (even : Bool) (i : Fin 3) :
    parityCurlMoment even i = if even then ![(12 : ℝ), 6, 0] i else 0 := by
  rw [parityCurlMoment, sum_filter, Coordinates.cell_sum layout admitted]
  change (∑ x : Fin 8, ∑ y : Fin 4, ∑ z : Fin 3,
    if parityBlock (cellAt (x, y, z)) = even then
      centeredCurl layout admitted unitSpacing (velocity 0) i (cellAt (x, y, z)) ^ 2 else 0) = _
  simp only [parityBlock_at, evenParity, centeredCurl_at, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  cases even <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, verticalX, verticalY, centeredDifference, finRotate_apply,
      finRotate_symm_apply, Fin.add_def, Fin.sub_def]

theorem parityBlockAlignment_eq (amplitude : ℝ) :
    blockAlignment layout admitted unitSpacing parityBlock (velocity 0) (parityStrain amplitude) = amplitude / 8 := by
  change (∑ even : Bool, ∑ i : Fin 3, ∑ j : Fin 3, (∑ cell ∈ univ with parityBlock cell = even,
    centeredCurl layout admitted unitSpacing (velocity 0) i cell *
      centeredCurl layout admitted unitSpacing (velocity 0) j cell) * parityStrain amplitude i j even) / 96 = _
  have moment := parityCurlMoment_eq
  unfold parityCurlMoment at moment
  simp only [Fin.sum_univ_three, parityStrain, mul_zero, zero_add, add_zero,
    ← pow_two, moment, Fintype.sum_bool]
  norm_num
  ring

/-- The parity blocks reconstruct the signed difference from the actual common
filtered field. The omitted curl and within-block strain variation both vanish. -/
theorem mean_difference_eq_parityBlockAlignment (amplitude : ℝ) :
    mean layout admitted unitSpacing (velocity amplitude) -
      mean layout admitted unitSpacing (halfPeriodFilter (velocity amplitude)) =
        blockAlignment layout admitted unitSpacing parityBlock (halfPeriodFilter (velocity amplitude))
          (parityStrain amplitude) := by
  rw [halfPeriodFilter_velocity]
  have alignment := mean_add_sub_eq_blockAlignment_of_centeredCurl_eq_zero layout admitted unitSpacing
    parityBlock (velocity 0) (discarded amplitude) (parityStrain amplitude) (discarded_curl_zero amplitude)
    (discarded_strain_eq_parityStrain amplitude)
  rwa [retained_add_discarded] at alignment

end

end Navier.Grid3.VortexStretching.ParityRecovery
