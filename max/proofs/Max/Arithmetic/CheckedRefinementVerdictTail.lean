import Max.Arithmetic.CheckedRefinementVerdictWork
import Max.Arithmetic.CheckedRefinementVerdictMoments

/-! The extracted adjoint tail first accumulates energy, then materializes the receipt,
pairs it with the covector, and tests the strict threshold. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

theorem project_adjoint_tail {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (mode : BlockMode) (raw : RawMoments)
    (receipt : raw.Encodes S.target) (y : Slice Rational) (hy : y.length = S.target.length) (budget : Rational) :
    projectAdjoint (verdict.adjoint_tail (fieldsOf fields) (patchesOf S mode) (chartsOf S mode)
      raw.numerators raw.denominator y budget) = adjointTail S budget fields y := by
  have moments := adjoint_moments_eq raw S.target y receipt hS.target.1 hy
  unfold verdict.adjoint_tail adjointTail
  rw [total_energy_eq hS fields count mode]
  cases totalEnergy S fields with
  | fail | div => rfl
  | ok o => cases o with
    | none => rfl
    | some e =>
      simp only [bindC, bind_tc_ok]
      cases hr : verdict.adjoint_tail_loop raw.numerators raw.denominator (Array.repeat 64#usize Rational.ZERO) 0#usize with
      | fail | div => simp [hr] at moments
      | ok a =>
        simp only [hr, bind_tc_ok] at moments
        simp only [bind_tc_ok, moments]
        cases checked_dot S.target 0#usize 1#usize y with
        | fail | div => rfl
        | ok o => cases o with
          | none => rfl
          | some pairing =>
            simp only [bind_tc_ok]
            cases budget.mul e with
            | fail | div => rfl
            | ok o => cases o with
              | none => rfl
              | some threshold =>
                simp only [bind_tc_ok]
                cases pairing.strict_point threshold with
                | fail | div => rfl
                | ok o => cases o with
                  | none => rfl
                  | some b => cases b <;> rfl

end Max.CheckedRefinementVerdict
