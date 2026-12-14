import Navier.CompleteWorkWitness.SourceFactors
import Navier.CompleteWorkWitness.SourceInput

/-! Source-derived bounded writes into the complete3-by5 coefficient storage.
The coefficient is the same twice-strain polynomial admitted above. -/
namespace Navier.CompleteWorkWitness.SourceEntry
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation Navier.CompleteWork.Kernel
open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

private theorem affine_bound (value : SourceInput.SourceAffine) (t : Fin 3) :
    (TestPolynomial.affineCoefficient (SourceInput.affineView value) t).natAbs≤2^63 := by
  fin_cases t
  · exact Words.word_natAbs_bound value.constant
  · exact Words.word_natAbs_bound value.slope
  · norm_num [TestPolynomial.affineCoefficient]

theorem combination_exact (test : SourceInput.SourceTest) (m : Fin 6) (i j : Fin 3)
    (t : Fin 3) (d : Fin 5) :
    free_surface.complete_work.paired_witness.combine_test_coefficients
      (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).transverse t))
      (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).poloidal t))
      (SourceFactors.factors m i j d)=
      ok (.Ok (encodeSigned (TestPolynomial.polynomial (SourceInput.view test) m i j t d))) := by
  exact SourceFactors.combine_fixed _ _
    (affine_bound (SourceInput.modeWords test m).transverse t)
    (affine_bound (SourceInput.modeWords test m).poloidal t) m i j d

theorem entry_encoded (p : FreeSurfaceTriadScaling.Polynomial) (test : SourceInput.SourceTest)
    (m : Fin 6) (i j : Fin 3) (t : Fin 3) (d : Fin 5)
    (point_fits : (p t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (sum_fits : (p t d+TestPolynomial.polynomial (SourceInput.view test) m i j t d).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.paired_witness.test_entry (MomentLeaves.encodePolynomial p)
      (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).transverse t))
      (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).poloidal t))
      (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
      (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 3#usize t) (ModeLeaves.wordOfFin 5#usize d)=
      ok (.Ok (),MomentLeaves.encodePolynomial (TensorLeaves.inserted p t d
        (TestPolynomial.polynomial (SourceInput.view test) m i j t d))) := by
  have value_fits : (TestPolynomial.polynomial (SourceInput.view test) m i j t d).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact (SourceInput.coefficient_bound test m i j t d).trans (by
      norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  unfold free_surface.complete_work.paired_witness.test_entry
  rw [SourceFactors.factors_exact,bind_tc_ok,combination_exact,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  exact TensorLeaves.insert_encoded p t d _ point_fits value_fits sum_fits

end
end Navier.CompleteWorkWitness.SourceEntry
