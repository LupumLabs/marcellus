import Navier.CompleteWorkWitness.Words
import Navier.CompleteWork.TensorLeaves

/-! The actual emitted fixed-factor kernel and checked signed combination.
Only the six-wave factors are closed computations; caller coefficient words
remain arbitrary over the complete I64 domain. -/
namespace Navier.CompleteWorkWitness.SourceFactors
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation Navier.CompleteWork.Kernel
open Navier.Semantics TestPolynomial
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

def word (z : ℤ) : Std.I64 := ⟨BitVec.ofInt 64 z⟩

theorem word_value (z : ℤ) (bounded : z.natAbs≤72) : (word z).val=z := by
  have absolute : |z|≤(72:ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast bounded
  have sides:=abs_le.mp absolute
  have limits : -(2^(IScalarTy.I64.numBits-1):ℤ)≤z ∧ z<2^(IScalarTy.I64.numBits-1) := by
    norm_num
    omega
  exact IScalar.ofInt_val_eq limits

def factors (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    free_surface.complete_work.paired_witness.StrainFactors :=
  ⟨word (transverseFactor m i j d),word (poloidalFactor m i j d)⟩

deriving instance DecidableEq for free_surface.complete_work.paired_witness.StrainFactors
deriving instance DecidableEq for Aeneas.Std.Error
deriving instance DecidableEq for Aeneas.Std.Result

theorem factors_exact (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    free_surface.complete_work.paired_witness.test_factors
      (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
      (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 5#usize d)=ok (factors m i j d) := by
  have exact_call : ∀ (m : Fin 6) (i j : Fin 3) (d : Fin 5),
      free_surface.complete_work.paired_witness.test_factors
        (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
        (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 5#usize d)=ok (factors m i j d) := by
    decide +kernel
  exact exact_call m i j d

theorem factors_values (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    (factors m i j d).transverse.val=transverseFactor m i j d ∧
    (factors m i j d).poloidal.val=poloidalFactor m i j d := by
  have bound:=factor_bound m i j d
  exact ⟨word_value _ (by omega),word_value _ (by omega)⟩

theorem combine_encoded (a b : ℤ)
    (f : free_surface.complete_work.paired_witness.StrainFactors)
    (a_fit : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (b_fit : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (tf_not_min : f.transverse≠IScalar.min .I64)
    (pf_not_min : f.poloidal≠IScalar.min .I64)
    (transverse_fits : (a*f.transverse.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (poloidal_fits : (b*f.poloidal.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (sum_fits : (a*f.transverse.val+b*f.poloidal.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.paired_witness.combine_test_coefficients (encodeSigned a) (encodeSigned b) f=
      ok (.Ok (encodeSigned (a*f.transverse.val+b*f.poloidal.val))) := by
  unfold free_surface.complete_work.paired_witness.combine_test_coefficients
  rw [Scalar.scale_encoded a a_fit f.transverse tf_not_min .Tensor,bind_tc_ok]
  simp only [signedResult,if_pos transverse_fits,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [Scalar.scale_encoded b b_fit f.poloidal pf_not_min .Tensor,bind_tc_ok]
  simp only [signedResult,if_pos poloidal_fits,bind_tc_ok]
  rw [Representation.add_encoded _ _ transverse_fits poloidal_fits .Tensor]
  simp only [signedResult,if_pos sum_fits]

theorem word_not_min (z : ℤ) (bounded : z.natAbs≤72) : word z≠IScalar.min .I64 := by
  rw [word_value z bounded]
  have absolute : |z|≤(72:ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast bounded
  have sides:=abs_le.mp absolute
  scalar_tac

theorem combine_fixed (a b : ℤ) (a_bound : a.natAbs≤2^63) (b_bound : b.natAbs≤2^63)
    (m : Fin 6) (i j : Fin 3) (d : Fin 5) :
    free_surface.complete_work.paired_witness.combine_test_coefficients
      (encodeSigned a) (encodeSigned b) (factors m i j d)=
      ok (.Ok (encodeSigned (a*transverseFactor m i j d+b*poloidalFactor m i j d))) := by
  have bound:=factor_bound m i j d
  have tf_bound : (transverseFactor m i j d).natAbs≤72 := by omega
  have pf_bound : (poloidalFactor m i j d).natAbs≤72 := by omega
  have small : 2^63*72<Navier.FreeSurface.ResidualArithmetic.capacity := by
    norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]
  have positive : (0:ℕ)<72 := by decide
  have fit_a : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt a_bound (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) small)
  have fit_b : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt b_bound (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) small)
  have fits_t : (a*transverseFactor m i j d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul a_bound tf_bound) small
  have fits_p : (b*poloidalFactor m i j d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul b_bound pf_bound) small
  have fits_sum : (a*transverseFactor m i j d+b*poloidalFactor m i j d).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    calc
      _≤2^63*(transverseFactor m i j d).natAbs+2^63*(poloidalFactor m i j d).natAbs :=
        Nat.add_le_add (Nat.mul_le_mul_right _ a_bound) (Nat.mul_le_mul_right _ b_bound)
      _=2^63*((transverseFactor m i j d).natAbs+(poloidalFactor m i j d).natAbs) := by ring
      _≤2^63*72 := Nat.mul_le_mul_left _ bound
      _<Navier.FreeSurface.ResidualArithmetic.capacity := small
  have called:=combine_encoded a b (factors m i j d) fit_a fit_b
    (word_not_min _ tf_bound) (word_not_min _ pf_bound)
  rw [(factors_values m i j d).1,(factors_values m i j d).2] at called
  exact called fits_t fits_p fits_sum

end
end Navier.CompleteWorkWitness.SourceFactors
