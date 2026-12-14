import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Data.Real.Basic

/-! The mode count of a pair of forms is the negative index of the shifted form. On a
finite-dimensional space a good subspace bounds it by codimension, a pullback and a larger
base do not raise it, and for a diagonalized pair with eigenvalues at most one the trace deficit
bounds it. It counts generalized eigenvalues below the threshold only in finite dimension with a
positive-definite reference (`modeCount_eq_ncard`); on an infinite-dimensional space it is
zero. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Negative index of the shifted form `QB - c QR`, Mathlib's `sigNeg`. It is a count only on a
finite-dimensional space: on an infinite-dimensional one it is zero, see
`Controls.modeCount_infinite_dimensional_zero`. In finite dimension with `QR` positive definite
it is the number of generalized eigenvalues of `(QB, QR)` strictly below `c`, see
`modeCount_eq_ncard`; for an indefinite reference it need not be, see
`Controls.modeCount_indefinite_control`. -/
def modeCount (QB QR : QuadraticForm ℝ V) (c : ℝ) : ℕ :=
  sigNeg (QB - c • QR)

theorem shifted_apply (QB QR : QuadraticForm ℝ V) (c : ℝ) (x : V) :
    (QB - c • QR) x = QB x - c * QR x := by
  simp [QuadraticMap.sub_apply, QuadraticMap.smul_apply]

/-- Codimension criterion: a subspace where the base form dominates `c` times the reference
form leaves room for at most its codimension of strict modes. -/
theorem modeCount_add_finrank_le [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V} {c : ℝ}
    {J : Submodule ℝ V} (hJ : ∀ x ∈ J, c * QR x ≤ QB x) :
    modeCount QB QR c + finrank ℝ J ≤ finrank ℝ V := by
  rw [modeCount, ← sigPos_neg]
  refine QuadraticForm.sigPos_add_finrank_le_of_nonpos fun x hx => ?_
  rw [QuadraticMap.neg_apply, shifted_apply]
  linarith [hJ x hx]

/-- If the base form dominates `c` times the reference form everywhere, there are no strict
modes below `c`. -/
theorem modeCount_eq_zero_of_le [FiniteDimensional ℝ V] {QB QR : QuadraticForm ℝ V} {c : ℝ}
    (h : ∀ x, c * QR x ≤ QB x) : modeCount QB QR c = 0 := by
  have hJ := modeCount_add_finrank_le (J := ⊤) fun x _ => h x
  rw [finrank_top] at hJ
  omega

/-- A common nonnegative part added to both pulled-back forms cannot raise the count.
This passes the bound from the full load space to the physical complement. -/
theorem modeCount_le_of_pullback [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {QB QR : QuadraticForm ℝ V} {QB' QR' : QuadraticForm ℝ W} (T : V →ₗ[ℝ] W) (P : V → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hB : ∀ x, QB x = QB' (T x) + P x)
    (hR : ∀ x, QR x = QR' (T x) + P x) {c : ℝ} (hc : c ≤ 1) :
    modeCount QB QR c ≤ modeCount QB' QR' c := by
  have hshift (x : V) :
      (QB - c • QR) x = (QB' - c • QR') (T x) + (1 - c) * P x := by
    rw [shifted_apply, shifted_apply, hB, hR]
    ring
  obtain ⟨U, hU, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (QB - c • QR)
  have hlt {u : V} (hu : u ∈ U) (h0 : u ≠ 0) : (QB' - c • QR') (T u) < 0 := by
    have h := hneg ⟨u, hu⟩ (by simpa using h0)
    rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply, hshift] at h
    nlinarith [hP u, mul_nonneg (sub_nonneg.mpr hc) (hP u)]
  let S : U →ₗ[ℝ] W := T ∘ₗ U.subtype
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra h0
    have h := hlt u.2 (by simpa using h0)
    rw [show T u = 0 from hu, map_zero] at h
    exact lt_irrefl 0 h
  rw [modeCount, ← hU, ← LinearMap.finrank_range_of_inj hinj]
  refine le_sigNeg_of_negDef _ fun y hy => ?_
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp y.2
  have h0 : (u : V) ≠ 0 := by
    rintro h
    apply hy
    ext
    simp [← hu, S, h]
  rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply, ← hu]
  exact neg_pos.mpr (hlt u.2 h0)

/-- A pointwise larger base form has no larger strict count. -/
theorem modeCount_antitone_base [FiniteDimensional ℝ V] {QB QB' QR : QuadraticForm ℝ V}
    {c : ℝ} (h : ∀ x, QB x ≤ QB' x) :
    modeCount QB' QR c ≤ modeCount QB QR c := by
  obtain ⟨U, hU, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (QB' - c • QR)
  rw [modeCount, ← hU]
  refine le_sigNeg_of_negDef _ fun x hx => ?_
  have h' := hneg x hx
  rw [QuadraticMap.restrict_apply, QuadraticMap.neg_apply, shifted_apply] at h' ⊢
  linarith [h x]

/-- Generalized eigenvalue reading on a finite-dimensional space: if `QR` is the
positive-definite sum of squares in the coordinates `e` and `QB` has weights `lam` there, the
count is the number of weights below `c`. -/
theorem modeCount_eq_ncard [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {QB QR : QuadraticForm ℝ V}
    (e : V ≃ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ) (hB : ∀ x, QB x = ∑ i, lam i * e x i ^ 2)
    (hR : ∀ x, QR x = ∑ i, e x i ^ 2) (c : ℝ) :
    modeCount QB QR c = {i | lam i < c}.ncard := by
  have hiso : QuadraticMap.Equivalent (QB - c • QR)
      (QuadraticMap.weightedSumSquares ℝ fun i => lam i - c) := by
    refine ⟨⟨e, fun x => ?_⟩⟩
    rw [QuadraticMap.weightedSumSquares_apply, shifted_apply, hB, hR, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (lam i - c) * (e x i * e x i) = lam i * e x i ^ 2 - c * e x i ^ 2
    ring
  rw [modeCount, QuadraticForm.sigNeg_of_equiv_weightedSumSquares hiso]
  simp only [sub_neg]

/-- A sum of nonnegative deficits bounds `δ` times the number of deficits above `δ`. -/
theorem card_mul_le_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (δ : ℝ) :
    δ * (Finset.univ.filter fun i => δ < d i).card ≤ ∑ i, d i := by
  calc δ * (Finset.univ.filter fun i => δ < d i).card
      = ∑ _i ∈ Finset.univ.filter fun i => δ < d i, δ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Finset.univ.filter fun i => δ < d i, d i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i, d i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hd i

/-- At `δ = 3/4` the count of deficits above `3/4` is at most `4/3` of the trace. -/
theorem card_le_four_thirds_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ((Finset.univ.filter fun i => 3 / 4 < d i).card : ℝ) ≤ 4 / 3 * ∑ i, d i := by
  linarith [card_mul_le_sum d hd (3 / 4)]

/-- On a finite-dimensional space, for a pair diagonalized by `e` with eigenvalues at most one,
the trace deficit bounds `1 - c` times the strict count. -/
theorem modeCount_mul_le_trace [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {QB QR : QuadraticForm ℝ V}
    (e : V ≃ₗ[ℝ] (ι → ℝ)) (lam : ι → ℝ) (hB : ∀ x, QB x = ∑ i, lam i * e x i ^ 2)
    (hR : ∀ x, QR x = ∑ i, e x i ^ 2) (hlam : ∀ i, lam i ≤ 1) (c : ℝ) :
    (1 - c) * modeCount QB QR c ≤ ∑ i, (1 - lam i) := by
  classical
  have hcount : modeCount QB QR c = (Finset.univ.filter fun i => 1 - c < 1 - lam i).card := by
    rw [modeCount_eq_ncard e lam hB hR, Set.ncard_eq_toFinset_card', Set.toFinset_setOf]
    congr 2
    ext i
    constructor <;> intro h <;> linarith
  rw [hcount]
  exact card_mul_le_sum (fun i => 1 - lam i) (fun i => sub_nonneg.mpr (hlam i)) (1 - c)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
