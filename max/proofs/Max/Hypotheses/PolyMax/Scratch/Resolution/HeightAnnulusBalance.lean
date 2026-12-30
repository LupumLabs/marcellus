import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusAngular
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCover

/-! # A large quadratic field response forces balanced slopes

A small first derivative bounds the signed monopole by the exterior
slope and the approximation errors. A large second derivative supplies
an axial moment, which then forces both unsigned reference slopes to
survive. The local condition uses the operator norm alone. No choice
of a globally continuous eigenframe is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBalance

open Electrostatics Conditioned Conditioned.WeakSite HeightAnnulusSplit HeightAnnulusCases
open BranchSpectrum BranchBinarySlice BranchHarmonicCubic SplitScale BranchMoment
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {A : Finset (Fin n)}

theorem peak [NeZero n] (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (large : Large p q x K) :
    ∃ e : Space, ‖e‖ = 1 ∧ slope p q x ≤ 2^(K+9) * (gap p x * |moment p q x e e|) := by
  obtain ⟨U,M,top⟩ := maximum off q
  have away : ∀ i, U x ≠ (U ∘ p) i := fun i => U.injective.ne (off i)
  have low := BranchHarmonicPeak.amplitude live away top (BranchBinaryFrame.large U off large)
  let e := U.symm (basis 1)
  have a : cubic p q x e = M := by
    rw [← move U off,show U e = basis 1 from U.apply_symm_apply _,top.value]
  have gp := gap_pos off
  have sp := slope_pos live off
  have b : 2*slope p q x*M = gap p x * moment p q x e e := by
    rw [← a,cubic,diagonal off,BranchFlatNormal.leading,
      real_inner_smul_right,← BranchFlatField.projection]
    field_simp
  refine ⟨e,by unfold e; rw [U.symm.norm_map,unit],?_⟩
  have d := mul_le_mul_of_nonneg_left (le_abs_self (moment p q x e e)) gp.le
  apply le_trans _ (mul_le_mul_of_nonneg_left d (by positivity))
  rw [← b]
  rw [show K+10 = (K+9)+1 by omega,pow_succ] at low
  linarith only [mul_le_mul_of_nonneg_left low sp.le]

theorem monopole_bound (h : Split A p c x (tol L)) (q : Fin n → ℝ) :
    |monopole A q| / dist x c^3 ≤ ‖jacobian p q x‖ +
      16384 * tol L * (mass A q / dist x c^3 + farSlope A p q c) + 4 * farSlope A p q c := by
  let D := jacobian p q x
  let B := linear A p q c
  let E := derivative (monopole A q) (x-c)
  have lo := derivative_lower (monopole A q) (sub_ne_zero.mpr (dist_pos.mp h.pos)) (basis 1)
  rw [unit,mul_one,← dist_eq_norm] at lo
  apply lo.trans
  let R := D-(E+B)
  have id : E = D-R-B := by unfold R; abel
  apply (E.le_opNorm (basis 1)).trans
  rw [unit,mul_one]
  rw [id]
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add le_rfl (HeightAnnulusEstimate.error h q)))
    (HeightAnnulusEstimate.linear_bound h q))

theorem scalar {I S Q σ D M : ℝ} (ip : 0 ≤ I) (sp : 0 ≤ S) (pos : 0 < σ)
    (ref : I+S ≤ 8*σ) (weak : Q ≤ I) (flat : 2^L*D ≤ 2*σ)
    (first : Q ≤ D + 16384 * tol L * (I+S) + 4*S)
    (second : M ≤ 2^28 * tol L * (I+S) + 24*Q)
    (high : 1024*σ ≤ 2^L*M) : 0 < S ∧ tol L*S ≤ I ∧ tol L*I ≤ S := by
  have t := positive L
  have a : (0:ℝ) < 2^L := by positivity
  have tiny : 2^28 * (2^L * tol L * (I+S)) ≤ σ := by
    rw [price]
    linarith only [ref,pos]
  have few : 0 ≤ 2^L * tol L * (I+S) := by positivity
  have lo : 32*σ < 2^L*Q := by
    linarith only [high,mul_le_mul_of_nonneg_left second a.le,tiny,pos]
  have right : σ < 2^L*S := by
    linarith only [lo,mul_le_mul_of_nonneg_left first a.le,flat,tiny,few,pos]
  have left : σ < 2^L*I := by
    linarith only [lo,mul_le_mul_of_nonneg_left weak a.le,pos]
  refine ⟨pos_of_mul_pos_right (pos.trans right) a.le,?_,?_⟩
  · apply le_of_mul_le_mul_left _ a
    linarith only [left,tiny,few,mul_nonneg (mul_nonneg a.le t.le) ip]
  apply le_of_mul_le_mul_left _ a
  linarith only [right,tiny,few,mul_nonneg (mul_nonneg a.le t.le) sp]

theorem balanced [NeZero n] (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (large : Large p q x K) (flat : Flat p q x L) (threshold : K+19 ≤ L)
    (rad : gap p x = dist x c) (h : Split A p c x (tol L)) :
    0 < farSlope A p q c ∧ tol L * farSlope A p q c ≤ mass A q / dist x c^3 ∧
      tol L * (mass A q / dist x c^3) ≤ farSlope A p q c := by
  obtain ⟨e,one,low⟩ := peak live off large
  rw [rad] at low
  have hi : 1024*slope p q x ≤ 2^L * (dist x c * |moment p q x e e|) := by
    apply (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 1024)).trans
    rw [← mul_assoc,show (1024:ℝ) = 2^10 by norm_num,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [Flat,fderiv_field off] at flat
  exact scalar (div_nonneg (mass_nonneg A q) (by positivity)) (farSlope_nonneg ..)
    (slope_pos live off) (h.compare q) (div_le_div_of_nonneg_right (monopole_le A q)
      (by positivity)) flat (monopole_bound h q) (HeightAnnulusAngular.estimate h q one) hi

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBalance
