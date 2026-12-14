import Max.Frontiers.MixedPairingNative
import Max.Remeshing.SymmetricTetrahedralAssembly
import Max.Frontiers.SixthMomentNative
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Native replay of the cubic Gram and the cover comparison on the symmetric tetrahedra. -/

namespace Max.SymmetricTetrahedralReplay

open Aeneas Aeneas.Std Result Matrix
open Max.MixedPairing Max.MixedPairingNative MaxMixedGramSource
open Max.SymmetricTetrahedralAssembly

set_option autoImplicit false

private def blockWeights : Slice U16 := ⟨[4988#u16, 30900#u16], by
  change 2 ≤ Usize.max
  scalar_tac⟩

private def blockFactors : Slice (Std.Array I16 3#usize) :=
  ⟨[Std.Array.make 3#usize [2#i16, (-1)#i16, (-1)#i16],
    Std.Array.make 3#usize [0#i16, 1#i16, (-1)#i16]], by
    change 2 ≤ Usize.max
    scalar_tac⟩

private def blockEntries : Matrix (Fin 3) (Fin 3) I64 :=
  !![19952#i64, (-9976)#i64, (-9976)#i64;
     (-9976)#i64, 35888#i64, (-25912)#i64;
     (-9976)#i64, (-25912)#i64, 35888#i64]

private theorem block_checked (i j : Fin (3#usize : Usize).val) :
    check_entry blockWeights blockFactors (columnWord i) (columnWord j) (blockEntries i j) =
      ok .Equal := by
  apply (check_entry_equal_iff ..).mpr
  refine ⟨⟨rfl, by simpa using i.isLt, by simpa using j.isLt⟩, ⟨by decide, by decide⟩, ?_⟩
  rw [columnWord_val, columnWord_val]
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide

/-- Positive diagonals still require the signed mixed entry. -/
theorem flipped_mixed_entry_rejected :
    check_entry blockWeights blockFactors (columnWord (C := 3#usize) (1 : Fin 3))
      (columnWord (C := 3#usize) (2 : Fin 3)) 25912#i64 =
      ok .Unequal := by
  have checked := (check_entry_equal_iff ..).mp (block_checked (1 : Fin 3) (2 : Fin 3))
  rw [check_entry_execution, entryVerdict, if_pos checked.1, if_pos checked.2.1, checked.2.2]
  rw [if_neg (by decide : (blockEntries (1 : Fin 3) (2 : Fin 3)).val ≠ (25912#i64 : I64).val)]

private noncomputable def blockGram : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (1 / 2835) * ((blockEntries i j).val : ℝ)

private noncomputable def cubicBlock (x y z : ℝ) : Fin 3 → ℝ := ![x^3, x * y^2, x * z^2]

private theorem block_nonnegative (x y z : ℝ) : 0 ≤ energy blockGram (cubicBlock x y z) :=
  checked_gram_nonnegative blockWeights blockFactors blockEntries (1 / 2835) (by norm_num)
    block_checked (cubicBlock x y z)

private theorem block_expansion (x y z : ℝ) : energy blockGram (cubicBlock x y z) =
    (4988 / 2835) * (x * (2 * x^2 - y^2 - z^2))^2 +
      (30900 / 2835) * (x * (y^2 - z^2))^2 := by
  norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_succ, blockGram, cubicBlock, blockEntries]
  ring

/-- The exact Gram identity checks all sextic coefficients, including the absent terms. -/
theorem sharp_bound_of_checked_gram (e : Edges) (admitted : complementary e) :
    sixthMoment e ≤ (53225 / 57243648) * graphEnergy 1 e ^ 3 := by
  rw [← chart_full admitted]
  generalize chartCoordinates e 0 = x, chartCoordinates e 1 = y, chartCoordinates e 2 = z
  rw [sixthMoment_chart, graphEnergy_chart]
  apply sub_nonneg.mp
  calc
    0 ≤ energy blockGram (cubicBlock x y z) + energy blockGram (cubicBlock y z x) +
        energy blockGram (cubicBlock z x y) :=
      add_nonneg (add_nonneg (block_nonnegative x y z) (block_nonnegative y z x))
        (block_nonnegative z x y)
    _ = _ := by simp only [block_expansion, reducedSextic]; ring

open MaxSixthMomentSource (Ratio check_cube)
open Max.SixthMomentNative (decode check_cube_certified_iff)

private def momentWord : Ratio := ⟨53225#u16, 27951#u16, (-11)#i8⟩
private def volumeWord : Ratio := ⟨2#u16, 3#u16, 0#i8⟩
private def unitFraction (denominator : U16) : Ratio := ⟨1#u16, denominator, 0#i8⟩

theorem reuse_cube_certified :
    check_cube momentWord volumeWord (unitFraction 12#u16) = ok .Certified := rfl

/-- The sharp moment constant gives an insufficient budget at fraction `1/20`. -/
theorem tighter_reuse_cube_insufficient :
    check_cube momentWord volumeWord (unitFraction 20#u16) = ok .Insufficient := rfl

theorem reuse_cube_bound : (53225 / 57243648 : ℝ) * (2 / 3) ^ 2 ≤ (1 / 12) ^ 3 := by
  have bound := ((check_cube_certified_iff _ _ _).mp reuse_cube_certified).2
  have hm : decode momentWord = 53225 / 57243648 := by
    norm_num [decode, momentWord, show (53225#u16 : U16).val = 53225 from rfl,
      show (27951#u16 : U16).val = 27951 from rfl, show ((-11)#i8 : I8).val = -11 from rfl]
  have hv : decode volumeWord = 2 / 3 := by
    norm_num [decode, volumeWord, show (2#u16 : U16).val = 2 from rfl,
      show (3#u16 : U16).val = 3 from rfl, show (0#i8 : I8).val = 0 from rfl]
  have ha : decode (unitFraction 12#u16) = 1 / 12 := by
    norm_num [decode, unitFraction, show (1#u16 : U16).val = 1 from rfl,
      show (12#u16 : U16).val = 12 from rfl, show (0#i8 : I8).val = 0 from rfl]
  simpa only [hm, hv, ha] using bound

/-- The attaining mode rules out the reusable cap for fraction `1/20` and volume `2/3`. -/
theorem tighter_reuse_cap_refuted :
    ¬ ∀ e : Edges, complementary e → sixthMoment e ≤ (9 / 32000) * graphEnergy 1 e ^ 3 := by
  intro claimed
  have lower := sharp_lower claimed
  norm_num at lower

end Max.SymmetricTetrahedralReplay

/-- info: 'Max.SymmetricTetrahedralReplay.sharp_bound_of_checked_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralReplay.sharp_bound_of_checked_gram
