import Max.BackwardEuler.OneModeEnvelopeData
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.NumberTheory.Real.Irrational

/-! # The full rate set of the five-piece one-mode envelope -/

namespace Max.OneModeEnvelope

set_option autoImplicit false

open RemeshingQuadraticEnvelope
open scoped BigOperators Matrix

/-- The comparison of H against one of the original pieces. -/
noncomputable def selectedGuard (i : Piece) (y : Aug → ℝ) : ℝ :=
  eval (pieces 0) y - eval (pieces i) y

/-- The selected generator residual, with the rates ordered as J, P, K, Q. -/
noncomputable def selectedFullResidual (rJ rP rK rQ : ℝ) (y : Aug → ℝ) : ℝ :=
  -eval (generatorDerivative generator (pieces 0)) y -
    rJ * selectedGuard 1 y - rP * selectedGuard 2 y -
    rK * selectedGuard 3 y - rQ * selectedGuard 4 y

private abbrev state (a b u w : ℝ) : Aug → ℝ :=
  augment ![a, u, w] b

private theorem state_eta (y : Aug → ℝ) :
    state (y (.inl 0)) (y (.inr ())) (y (.inl 1)) (y (.inl 2)) = y := by
  funext i
  cases i with
  | inl i => fin_cases i <;> rfl
  | inr i => cases i; rfl

private theorem guard_on_state (i : Piece) (a b u w : ℝ) :
    selectedGuard i (state a b u w) =
      pieceValue 0 a b u w - pieceValue i a b u w := by
  simp only [selectedGuard, state, piece_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  rfl

private theorem residual_on_state (rJ rP rK rQ a b u w : ℝ) :
    selectedFullResidual rJ rP rK rQ (state a b u w) =
      negativeDerivativeValue 0 a b u w -
        rJ * (pieceValue 0 a b u w - pieceValue 1 a b u w) -
        rP * (pieceValue 0 a b u w - pieceValue 2 a b u w) -
        rK * (pieceValue 0 a b u w - pieceValue 3 a b u w) -
        rQ * (pieceValue 0 a b u w - pieceValue 4 a b u w) := by
  simp only [selectedFullResidual, guard_on_state, state, negative_derivative_eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rfl

private theorem sqrt_two_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private noncomputable abbrev v₁ : Aug → ℝ := state 1 (-Real.sqrt 2) 0 0
private noncomputable abbrev v₂ : Aug → ℝ := state 0 0 (Real.sqrt 2) (-1)

/-- The pairing with the exposing matrix is the weighted sum at v₁ and v₂. -/
private theorem residual_trace (rJ rP rK rQ : ℝ) :
    Real.sqrt 2 * selectedFullResidual rJ rP rK rQ v₁ +
      selectedFullResidual rJ rP rK rQ v₂ =
        -(rK * (4 * Real.sqrt 2 - 3)) - rQ * (16384 * (1 - Real.sqrt 2 / 4)) := by
  simp only [v₁, v₂, residual_on_state]
  generalize hα : Real.sqrt 2 = α
  have hαsq : α ^ 2 = 2 := hα ▸ sqrt_two_sq
  norm_num [pieceValue, negativeDerivativeValue]
  linear_combination (rJ * (α / 2) - rP + rK * (α / 2 + 1) - 16384 * rQ) * hαsq

private theorem residual_along_u (rJ rP t : ℝ) :
    selectedFullResidual rJ rP 0 0 (state 1 (-Real.sqrt 2) t 0) =
      selectedFullResidual rJ rP 0 0 v₁ + rP * t ^ 2 + 2 * (1 - rP) * t := by
  norm_num [v₁, residual_on_state, pieceValue, negativeDerivativeValue]
  ring

private theorem residual_along_a (rJ rP t : ℝ) :
    selectedFullResidual rJ rP 0 0 (state (1 + t) (-Real.sqrt 2) 0 0) =
      selectedFullResidual rJ rP 0 0 v₁ + rJ * t ^ 2 + 2 * (rJ - Real.sqrt 2 * rP) * t := by
  norm_num [v₁, residual_on_state, pieceValue, negativeDerivativeValue]
  ring

private theorem linear_term_eq_zero {p q : ℝ}
    (h : ∀ t : ℝ, 0 ≤ p * t ^ 2 + q * t) : q = 0 := by
  have hd := discrim_le_zero (a := p) (b := q) (c := 0) (fun t => by
    simpa only [← pow_two, add_zero] using h t)
  have hsq : q ^ 2 ≤ 0 := by simpa [discrim] using hd
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg q))

/-- The full four-rate residual is nonnegative at every real augmented state
exactly at the stated rates. Only the last two rates need sign assumptions. -/
theorem selected_full_rate_iff (rJ rP rK rQ : ℝ) (hK : 0 ≤ rK) (hQ : 0 ≤ rQ) :
    (∀ y : Aug → ℝ, 0 ≤ selectedFullResidual rJ rP rK rQ y) ↔
      rJ = Real.sqrt 2 ∧ rP = 1 ∧ rK = 0 ∧ rQ = 0 := by
  constructor
  · intro nonneg
    have hαlower : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hαupper : Real.sqrt 2 < (2 : ℝ) :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hα : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hKcoeff : 0 < 4 * Real.sqrt 2 - 3 := by linarith only [hαlower]
    have hQcoeff : 0 < 16384 * (1 - Real.sqrt 2 / 4) := by linarith only [hαupper]
    have htrace := residual_trace rJ rP rK rQ
    have hv₁ := mul_nonneg hα.le (nonneg v₁)
    have hv₂ := nonneg v₂
    have hKterm := mul_nonneg hK hKcoeff.le
    have hQterm := mul_nonneg hQ hQcoeff.le
    have hKzero : rK = 0 := by
      have hz : rK * (4 * Real.sqrt 2 - 3) = 0 := by
        linarith only [htrace, hv₁, hv₂, hKterm, hQterm]
      exact (mul_eq_zero.mp hz).resolve_right hKcoeff.ne'
    have hQzero : rQ = 0 := by
      have hz : rQ * (16384 * (1 - Real.sqrt 2 / 4)) = 0 := by
        linarith only [htrace, hv₁, hv₂, hKterm, hQterm]
      exact (mul_eq_zero.mp hz).resolve_right hQcoeff.ne'
    have hv₁zero : selectedFullResidual rJ rP 0 0 v₁ = 0 := by
      have hz : Real.sqrt 2 * selectedFullResidual rJ rP rK rQ v₁ = 0 := by
        linarith only [htrace, hv₁, hv₂, hKterm, hQterm]
      simpa only [hKzero, hQzero] using (mul_eq_zero.mp hz).resolve_left hα.ne'
    have hPlinear : 2 * (1 - rP) = 0 := linear_term_eq_zero fun t => by
      simpa only [hKzero, hQzero, residual_along_u, hv₁zero, zero_add] using
        nonneg (state 1 (-Real.sqrt 2) t 0)
    have hPone : rP = 1 := by linarith only [hPlinear]
    have hJlinear : 2 * (rJ - Real.sqrt 2 * rP) = 0 := linear_term_eq_zero fun t => by
      simpa only [hKzero, hQzero, residual_along_a, hv₁zero, zero_add] using
        nonneg (state (1 + t) (-Real.sqrt 2) 0 0)
    have hJroot : rJ = Real.sqrt 2 := by
      rw [hPone, mul_one] at hJlinear
      linarith only [hJlinear]
    exact ⟨hJroot, hPone, hKzero, hQzero⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ y
    let a := y (.inl 0)
    let b := y (.inr ())
    let u := y (.inl 1)
    let w := y (.inl 2)
    have hstate : state a b u w = y := state_eta y
    rw [← hstate, residual_on_state]
    simp only [one_mul, zero_mul, sub_zero]
    rw [selected_residual]
    positivity

/-- Nonnegative rational rates cannot make the selected residual globally nonnegative. -/
theorem no_rational_full_rate (rJ rP rK rQ : ℚ) (hK : 0 ≤ rK) (hQ : 0 ≤ rQ) :
    ¬ ∀ y : Aug → ℝ, 0 ≤ selectedFullResidual rJ rP rK rQ y := by
  intro h
  have hreal := (selected_full_rate_iff (rJ : ℝ) rP rK rQ
    (by exact_mod_cast hK) (by exact_mod_cast hQ)).mp h
  exact irrational_sqrt_two ⟨rJ, hreal.1⟩

/-- The existing rational generator-row checker rejects every witness for H. -/
theorem selected_generator_row_rejected (row : GeneratorRow Piece Coord) :
    checkGeneratorRow generator pieces 0 row = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨hn, hbound⟩ := generator_bound_of_checkGeneratorRow h
  apply no_rational_full_rate (row.rates 1) (row.rates 2) (row.rates 3) (row.rates 4)
    (by exact_mod_cast hn 3) (by exact_mod_cast hn 4)
  intro y
  specialize hbound y
  rw [Fin.sum_univ_succ, Fin.sum_univ_four,
    show Fin.succ (0 : Fin 4) = 1 from rfl, show Fin.succ (1 : Fin 4) = 2 from rfl,
    show Fin.succ (2 : Fin 4) = 3 from rfl, show Fin.succ (3 : Fin 4) = 4 from rfl,
    sub_self, mul_zero, zero_add] at hbound
  unfold selectedFullResidual selectedGuard
  linarith only [hbound]

/-- The closed active region of the selected piece in augmented coordinates. -/
def selectedActiveRegion : Set (Aug → ℝ) :=
  {y | ∀ i : Piece, eval (pieces i) y ≤ eval (pieces 0) y}

/-- The comparison with K is a nonnegative combination of the comparisons
with J and P and four weighted squares. -/
theorem selected_guard_K_identity (a b u w : ℝ) :
    selectedGuard 3 (augment ![a, u, w] b) =
      6 * selectedGuard 1 (augment ![a, u, w] b) +
      3 * selectedGuard 2 (augment ![a, u, w] b) +
        5 * (a + 3 * b / 5) ^ 2 + 7 / 10 * b ^ 2 +
        2 * (u + 3 * w / 2) ^ 2 + 1 / 2 * w ^ 2 := by
  norm_num [guard_on_state, pieceValue]
  ring

theorem selected_guard_K_redundant (y : Aug → ℝ)
    (hJ : 0 ≤ selectedGuard 1 y) (hP : 0 ≤ selectedGuard 2 y) :
    0 ≤ selectedGuard 3 y := by
  rw [← state_eta y] at hJ hP ⊢
  rw [selected_guard_K_identity]
  positivity

/-- Three original comparisons describe the full closed active region. -/
theorem selected_active_iff_three (y : Aug → ℝ) :
    y ∈ selectedActiveRegion ↔
      0 ≤ selectedGuard 1 y ∧ 0 ≤ selectedGuard 2 y ∧ 0 ≤ selectedGuard 4 y := by
  change (∀ i : Piece, eval (pieces i) y ≤ eval (pieces 0) y) ↔ _
  constructor
  · intro h
    exact ⟨sub_nonneg.mpr (h 1), sub_nonneg.mpr (h 2), sub_nonneg.mpr (h 4)⟩
  · rintro ⟨hJ, hP, hQ⟩ i
    have hK := selected_guard_K_redundant y hJ hP
    fin_cases i
    · exact le_rfl
    · exact sub_nonneg.mp hJ
    · exact sub_nonneg.mp hP
    · exact sub_nonneg.mp hK
    · exact sub_nonneg.mp hQ

/-- At the given rational point every original comparison is strict. -/
theorem selected_strict_activity (i : Piece) (hi : i ≠ 0) :
    0 < selectedGuard i (augment ![1, 13 / 10, -9 / 10] (-7 / 5)) := by
  fin_cases i <;> first
  | exact (hi rfl).elim
  | norm_num [guard_on_state, pieceValue]

/-- The closed active region has nonempty interior in the full augmented space. -/
theorem selected_active_has_interior : (interior selectedActiveRegion).Nonempty := by
  let strict : Set (Aug → ℝ) :=
    ⋂ i : {i : Piece // i ≠ 0}, {y | 0 < selectedGuard i.1 y}
  have hopen : IsOpen strict := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold selectedGuard eval
    fun_prop
  have hsub : strict ⊆ selectedActiveRegion := by
    intro y hy
    have h := Set.mem_iInter.mp hy
    exact (selected_active_iff_three y).mpr
      ⟨(h ⟨1, by decide⟩).le, (h ⟨2, by decide⟩).le, (h ⟨4, by decide⟩).le⟩
  refine ⟨augment ![1, 13 / 10, -9 / 10] (-7 / 5), interior_maximal hsub hopen ?_⟩
  exact Set.mem_iInter.mpr fun i => selected_strict_activity i.1 i.2

/-- The active region spans the augmented space, ruling out a forced linear equation. -/
theorem selected_active_span : Submodule.span ℝ selectedActiveRegion = ⊤ := by
  apply Submodule.eq_top_of_nonempty_interior'
  exact selected_active_has_interior.mono (interior_mono Submodule.subset_span)

private abbrev omitJ : Aug → ℝ := state (-1) 1 (-1) 0
private noncomputable abbrev omitQ : Aug → ℝ := state 2 0 2 (-5 / 4)
private noncomputable abbrev omitPAndK : Aug → ℝ := state (-1) 1 (9 / 10) (-9 / 10)

private theorem omit_J_guard_values :
    (fun i => selectedGuard i omitJ) = ![0, -3 / 2, 3, 7 / 2, 12290] := by
  funext i
  fin_cases i <;> norm_num [omitJ, guard_on_state, pieceValue, Matrix.cons_val]

private theorem omit_Q_guard_values :
    (fun i => selectedGuard i omitQ) = ![0, 1, 7 / 8, 471 / 16, -107512] := by
  funext i
  fin_cases i <;> norm_num [omitQ, guard_on_state, pieceValue, Matrix.cons_val]

private theorem omit_P_and_K_guard_values :
    (fun i => selectedGuard i omitPAndK) = ![0, 3 / 25, -403 / 100, -453 / 50, 53158 / 25] := by
  funext i
  fin_cases i <;> norm_num [omitPAndK, guard_on_state, pieceValue, Matrix.cons_val]

/-- Any sufficient subset of the original comparisons has at least three members. -/
theorem selected_at_least_three_guards (guards : Finset Piece)
    (sufficient : ∀ y : Aug → ℝ, (∀ i ∈ guards, 0 ≤ selectedGuard i y) →
      y ∈ selectedActiveRegion) :
    3 ≤ guards.card := by
  have negative_retained {y : Aug → ℝ} {i : Piece} (hi : selectedGuard i y < 0) :
      ∃ j ∈ guards, selectedGuard j y < 0 := by
    by_contra! h
    exact hi.not_ge (sub_nonneg.mpr (sufficient y h i))
  have hJ : (1 : Piece) ∈ guards := by
    obtain ⟨i, hi, hneg⟩ := negative_retained (y := omitJ) (i := 1) (by
      rw [congrFun omit_J_guard_values 1]
      norm_num)
    rw [congrFun omit_J_guard_values i] at hneg
    fin_cases i <;> norm_num [Matrix.cons_val] at hneg
    exact hi
  have hQ : (4 : Piece) ∈ guards := by
    obtain ⟨i, hi, hneg⟩ := negative_retained (y := omitQ) (i := 4) (by
      rw [congrFun omit_Q_guard_values 4]
      norm_num [Matrix.cons_val_four])
    rw [congrFun omit_Q_guard_values i] at hneg
    fin_cases i <;> norm_num [Matrix.cons_val] at hneg
    exact hi
  obtain ⟨i, hi, hneg⟩ := negative_retained (y := omitPAndK) (i := 2) (by
    rw [congrFun omit_P_and_K_guard_values 2]
    norm_num [Matrix.cons_val_two])
  rw [congrFun omit_P_and_K_guard_values i] at hneg
  have hiJ : i ≠ 1 := by
    intro h
    rw [h] at hneg
    norm_num at hneg
  have hiQ : i ≠ 4 := by
    intro h
    rw [h] at hneg
    norm_num [Matrix.cons_val_four] at hneg
  exact Finset.two_lt_card.mpr ⟨1, hJ, 4, hQ, i, hi, by decide, hiJ.symm, hiQ.symm⟩

end Max.OneModeEnvelope
