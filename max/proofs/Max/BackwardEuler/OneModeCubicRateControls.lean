import Max.Remeshing.RemeshingQuadraticEnvelopeRationalViolation
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Positivity

/-! # The one-mode cubic rate obstruction and rational closed branches

The anchor row in mode one has a unique pair of positive rates in a cubic
field. Its closed derivative implication also has a rational three-branch
proof. The cap holds for every piece, and the first companion violates the
closed derivative condition in the same mode.
-/

namespace Max.OneModeCubicRateControls

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open Polynomial (C X aeval monic_X_pow_sub_C natDegree_X_pow_sub_C)
open scoped Matrix

/-- The real cube root of two. -/
noncomputable def beta : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

theorem beta_cube : beta ^ 3 = 2 := by
  unfold beta
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem beta_nonneg : 0 ≤ beta := by
  unfold beta
  positivity

theorem beta_bounds : (5 / 4 : ℝ) < beta ∧ beta < (4 / 3 : ℝ) := by
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num) beta_nonneg (by decide : (3 : ℕ) ≠ 0)).mp
    rw [beta_cube]
    norm_num
  · apply (pow_lt_pow_iff_left₀ beta_nonneg (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [beta_cube]
    norm_num

private theorem eq_beta_of_cube {x : ℝ} (h : x ^ 3 = 2) : x = beta := by
  have hx : 0 ≤ x := by
    by_contra! hx
    nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx.le]
  exact (pow_left_inj₀ hx beta_nonneg (by decide : (3 : ℕ) ≠ 0)).mp (h.trans beta_cube.symm)

theorem irrational_beta : Irrational beta := by
  norm_num [beta]

theorem cubic_irreducible : Irreducible (X ^ 3 - C (2 : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3)
  intro q h
  have realCube : (q : ℝ) ^ 3 = 2 := by exact_mod_cast h
  exact irrational_beta ⟨q, eq_beta_of_cube realCube⟩

private theorem beta_aeval : aeval beta (X ^ 3 - C (2 : ℚ)) = 0 := by
  simp [beta_cube]

theorem minpoly_beta : minpoly ℚ beta = X ^ 3 - C 2 :=
  (minpoly.eq_of_irreducible_of_monic cubic_irreducible beta_aeval
    (monic_X_pow_sub_C _ (by decide))).symm

private theorem beta_adjoin_finrank :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({beta} : Set ℝ)) = 3 := by
  have integral : IsIntegral ℚ beta := ⟨X ^ 3 - C 2, monic_X_pow_sub_C _ (by decide), beta_aeval⟩
  rw [IntermediateField.adjoin.finrank integral, minpoly_beta, natDegree_X_pow_sub_C]

/-- The order-three residual in the congruence coordinates. -/
def momentMatrix (r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, s; r, s, 2; s, 2, 2 * r]

private def momentValue (r s x y z : ℝ) : ℝ :=
  x ^ 2 + 2 * r * x * y + 2 * s * x * z + s * y ^ 2 + 4 * y * z + 2 * r * z ^ 2

private theorem eval_momentMatrix (r s : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (momentMatrix r s *ᵥ v) = momentValue r s (v 0) (v 1) (v 2) := by
  norm_num [momentMatrix, momentValue, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val,
    Matrix.cons_val_two]
  ring

private theorem momentValue_square (x y z : ℝ) :
    momentValue beta (beta ^ 2) x y z = (x + beta * y + beta ^ 2 * z) ^ 2 := by
  unfold momentValue
  linear_combination -(2 * y * z + beta * z ^ 2) * beta_cube

private theorem momentValue_nonneg_iff (r s : ℝ) :
    (∀ x y z, 0 ≤ momentValue r s x y z) ↔ r = beta ∧ s = beta ^ 2 := by
  constructor
  · intro h
    -- Test the diagonal and the three principal two-coordinate forms.
    have hr : 0 ≤ r := by
      have := h 0 0 1
      norm_num [momentValue] at this
      linarith
    have hrs : r ^ 2 ≤ s := by
      have bound := h (-r) 1 0
      unfold momentValue at bound
      nlinarith only [bound]
    have hsr : s ^ 2 ≤ 2 * r := by
      have bound := h (-s) 0 1
      unfold momentValue at bound
      nlinarith only [bound]
    have hs : 0 < s := by
      by_contra! hs
      have heq : s = 0 := le_antisymm hs ((sq_nonneg r).trans hrs)
      have bound := h 0 (-1 - r) 1
      rw [heq] at bound
      unfold momentValue at bound
      nlinarith only [hr, bound]
    have hprod : 2 ≤ r * s := by
      by_contra! hprod
      have neg := mul_neg_of_pos_of_neg hs (sub_neg.mpr hprod)
      have bound := h 0 (-2) s
      unfold momentValue at bound
      nlinarith only [neg, bound]
    have hrpos : 0 < r := hr.lt_of_ne (by rintro rfl; norm_num at hprod)
    have hquad : (r ^ 2) ^ 2 ≤ s ^ 2 := (sq_le_sq₀ (sq_nonneg r) hs.le).mpr hrs
    have hcubUpper : r ^ 3 ≤ 2 := by
      refine le_of_mul_le_mul_left ?_ hrpos
      nlinarith only [hquad, hsr]
    have hcubLower : 2 ≤ r ^ 3 := by
      have bound := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hr hs.le)).mpr hprod
      nlinarith only [bound, mul_le_mul_of_nonneg_left hsr (sq_nonneg r)]
    have hcub : r ^ 3 = 2 := le_antisymm hcubUpper hcubLower
    have heq : r = beta := eq_beta_of_cube hcub
    have hsq : s ^ 2 ≤ (r ^ 2) ^ 2 := calc
      s ^ 2 ≤ 2 * r := hsr
      _ = r ^ 3 * r := by rw [hcub]
      _ = (r ^ 2) ^ 2 := by ring
    have hes : s = r ^ 2 := le_antisymm ((sq_le_sq₀ hs.le (sq_nonneg r)).mp hsq) hrs
    exact ⟨heq, by rw [hes, heq]⟩
  · rintro ⟨rfl, rfl⟩ x y z
    rw [momentValue_square]
    positivity

/-- The semidefinite locus of the affine pencil is a single cubic point. -/
theorem moment_psd_iff (r s : ℝ) : (momentMatrix r s).PosSemidef ↔ r = beta ∧ s = beta ^ 2 := by
  rw [← momentValue_nonneg_iff r s]
  constructor
  · intro h x y z
    have value := h.dotProduct_mulVec_nonneg ![x, y, z]
    change 0 ≤ ![x, y, z] ⬝ᵥ (momentMatrix r s *ᵥ ![x, y, z]) at value
    rw [eval_momentMatrix] at value
    exact value
  · intro h
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      change 0 ≤ v ⬝ᵥ (momentMatrix r s *ᵥ v)
      rw [eval_momentMatrix]
      exact h (v 0) (v 1) (v 2)

private def firstGuardValue (x y z : ℝ) : ℝ := 2 * x * y + 2 * z ^ 2

private def secondGuardValue (x y z : ℝ) : ℝ := 2 * x * z + y ^ 2

/-- Every real state belongs to at least one of the three closed sign branches. -/
theorem closed_branch_coverage (x y z : ℝ) : 0 ≤ x * y ∨ 0 ≤ x * z ∨ 0 ≤ y * z := by
  by_contra! neg
  have prod := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg.1 neg.2.1) neg.2.2
  have identity : (x * y) * (x * z) * (y * z) = (x * y * z) ^ 2 := by ring
  rw [identity] at prod
  exact (sq_nonneg _).not_gt prod

private theorem closed_branch_nonneg (x y z : ℝ) (h₁ : 0 ≤ firstGuardValue x y z)
    (h₂ : 0 ≤ secondGuardValue x y z) : 0 ≤ momentValue 2 3 x y z := by
  rcases closed_branch_coverage x y z with h | h | h
  · have identity : momentValue 2 3 x y z =
        2 * secondGuardValue x y z + 3 * (x * y) + (y + 2 * z + x / 2) ^ 2 + 3 / 4 * x ^ 2 := by
      unfold momentValue secondGuardValue
      ring
    rw [identity]
    positivity
  · have identity : momentValue 2 3 x y z =
        firstGuardValue x y z + 4 * (x * z) + (x + y + z) ^ 2 + (y + z) ^ 2 + y ^ 2 := by
      unfold momentValue firstGuardValue
      ring
    rw [identity]
    positivity
  · have identity : momentValue 2 3 x y z =
        2 * firstGuardValue x y z + 3 * secondGuardValue x y z + x ^ 2 + 4 * (y * z) := by
      unfold momentValue firstGuardValue secondGuardValue
      ring
    rw [identity]
    positivity

abbrev Coord := Fin 3
abbrev Aug := Coord ⊕ Unit
abbrev Piece := Fin 3

private def point {K : Type*} (a u w b : K) : Aug → K := Sum.elim ![a, u, w] (fun _ => b)

def gram : Form Coord := !![1, 0, 0; 0, 4, 4; 0, 4, 11 / 2]

def load : Coord → ℚ := ![0, -2, 0]

def generator : Form Coord := diagonal ![0, 1, 1]

def anchor : Form Aug := payoffForm gram load 0

def cap : Form Aug := payoffForm gram load 4

private def firstGuard : Form Aug :=
  payoffForm !![0, 0, 0; 0, 2, 1; 0, 1, 2] ![0, 0, -1] (-2)

private def secondGuard : Form Aug :=
  payoffForm !![0, 0, 0; 0, 1, 1; 0, 1, 2] ![0, -1, 1] 1

/-- The pieces are `Q`, `Q - B₁`, and `Q - B₂` in the report's order. -/
def pieces : Piece → Form Aug := ![anchor, anchor - firstGuard, anchor - secondGuard]

/-- Apply the report's `T` to `(u, w, b)` after removing the stationary `a` coordinate. -/
def congruenceCoordinates (q : Aug → ℝ) : Fin 3 → ℝ :=
  ![q (.inl 1) + q (.inl 2) + q (.inr ()), q (.inl 1) - q (.inr ()), q (.inl 2)]

private theorem congruenceCoordinates_inverse (x y z : ℝ) :
    congruenceCoordinates (point 0 ((x + y - z) / 2) z ((x - y - z) / 2)) = ![x, y, z] := by
  funext i
  fin_cases i <;> norm_num [congruenceCoordinates, point, Matrix.cons_val, Matrix.cons_val_two] <;> ring

private theorem first_comparison_eval (q : Aug → ℝ) :
    eval (pieces 0) q - eval (pieces 1) q =
      firstGuardValue (congruenceCoordinates q 0) (congruenceCoordinates q 1)
        (congruenceCoordinates q 2) := by
  rw [← eval_sub, show pieces 0 - pieces 1 = firstGuard by decide +kernel]
  norm_num [eval, firstGuard, firstGuardValue, congruenceCoordinates, payoffForm, mulVec,
    dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]
  ring

private theorem second_comparison_eval (q : Aug → ℝ) :
    eval (pieces 0) q - eval (pieces 2) q =
      secondGuardValue (congruenceCoordinates q 0) (congruenceCoordinates q 1)
        (congruenceCoordinates q 2) := by
  rw [← eval_sub, show pieces 0 - pieces 2 = secondGuard by decide +kernel]
  norm_num [eval, secondGuard, secondGuardValue, congruenceCoordinates, payoffForm, mulVec,
    dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]
  ring

private theorem negative_derivative_eval (q : Aug → ℝ) :
    -eval (generatorDerivative generator (pieces 0)) q =
      momentValue 2 3 (congruenceCoordinates q 0) (congruenceCoordinates q 1)
        (congruenceCoordinates q 2) := by
  have derivativeForm : generatorDerivative generator (pieces 0) =
      payoffForm !![0, 0, 0; 0, -8, -8; 0, -8, -11] ![0, 2, 0] 0 := by decide +kernel
  rw [derivativeForm]
  norm_num [eval, momentValue, congruenceCoordinates, payoffForm, mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_two]
  ring

/-- The three rational sign branches prove the actual anchor derivative condition,
including ties with either companion. -/
theorem anchor_derivative_nonpos (q : Aug → ℝ)
    (active : ∀ j, eval (pieces j) q ≤ eval (pieces 0) q) :
    eval (generatorDerivative generator (pieces 0)) q ≤ 0 := by
  have h₁ := sub_nonneg.mpr (active 1)
  have h₂ := sub_nonneg.mpr (active 2)
  rw [first_comparison_eval] at h₁
  rw [second_comparison_eval] at h₂
  rw [← neg_nonneg, negative_derivative_eval]
  exact closed_branch_nonneg _ _ _ h₁ h₂

/-- The actual anchor residual, allowing real rates on the two comparisons. -/
noncomputable def selectedResidual (r s : ℝ) (q : Aug → ℝ) : ℝ :=
  -eval (generatorDerivative generator (pieces 0)) q -
    r * (eval (pieces 0) q - eval (pieces 1) q) - s * (eval (pieces 0) q - eval (pieces 2) q)

private theorem selected_residual_eval (r s : ℝ) (q : Aug → ℝ) :
    selectedResidual r s q = momentValue (2 - r) (3 - s) (congruenceCoordinates q 0)
      (congruenceCoordinates q 1) (congruenceCoordinates q 2) := by
  unfold selectedResidual
  rw [first_comparison_eval, second_comparison_eval, negative_derivative_eval]
  unfold momentValue firstGuardValue secondGuardValue
  ring

/-- The anchor rate residual is nonnegative on the full augmented space exactly
at the reported pair. -/
theorem selected_rate_iff (r s : ℝ) :
    (∀ q, 0 ≤ selectedResidual r s q) ↔ r = 2 - beta ∧ s = 3 - beta ^ 2 := by
  constructor
  · intro h
    have pencil : ∀ x y z, 0 ≤ momentValue (2 - r) (3 - s) x y z := by
      intro x y z
      have value := h (point 0 ((x + y - z) / 2) z ((x - y - z) / 2))
      simpa [selected_residual_eval, congruenceCoordinates_inverse, Matrix.cons_val_two] using value
    obtain ⟨hr, hs⟩ := (momentValue_nonneg_iff _ _).mp pencil
    exact ⟨by linarith only [hr], by linarith only [hs]⟩
  · rintro ⟨rfl, rfl⟩ q
    rw [selected_residual_eval, sub_sub_cancel, sub_sub_cancel, momentValue_square]
    positivity

theorem selected_rates_pos : 0 < 2 - beta ∧ 0 < 3 - beta ^ 2 := by
  have upperSq := (sq_le_sq₀ beta_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)).mpr beta_bounds.2.le
  exact ⟨by linarith only [beta_bounds.2], by linarith only [upperSq]⟩

/-- At the unique rates, the full residual is the square of the transported
rank-one coefficient vector. -/
theorem selected_residual_square (q : Aug → ℝ) :
    selectedResidual (2 - beta) (3 - beta ^ 2) q =
      (congruenceCoordinates q 0 + beta * congruenceCoordinates q 1 +
        beta ^ 2 * congruenceCoordinates q 2) ^ 2 := by
  rw [selected_residual_eval, sub_sub_cancel, sub_sub_cancel, momentValue_square]

theorem no_rational_selected_rates (r s : ℚ) : ¬ (∀ q, 0 ≤ selectedResidual r s q) := by
  intro residual
  have hr := ((selected_rate_iff (r : ℝ) (s : ℝ)).mp residual).1
  apply irrational_beta
  refine ⟨2 - r, ?_⟩
  push_cast
  linarith only [hr]

/-- No rational generator row can certify the selected anchor comparison. -/
theorem no_rational_generator_row (row : GeneratorRow Piece Coord) :
    checkGeneratorRow generator pieces 0 row = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have bound := (generator_bound_of_checkGeneratorRow accepted).2
  apply no_rational_selected_rates (row.rates 1) (row.rates 2)
  intro q
  have h := bound q
  simp only [Fin.sum_univ_three, sub_self, mul_zero, zero_add] at h
  unfold selectedResidual
  nlinarith only [h]

private theorem beta_mem_of_first_rate_mem (K : IntermediateField ℚ ℝ) (h : 2 - beta ∈ K) :
    beta ∈ K := by
  have two : (2 : ℝ) ∈ K := K.natCast_mem 2
  simpa only [sub_sub_cancel] using K.sub_mem two h

/-- The field generated by both rates has degree three over the rationals. -/
theorem selected_rates_field_degree :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({2 - beta, 3 - beta ^ 2} : Set ℝ)) = 3 := by
  let K := IntermediateField.adjoin ℚ ({2 - beta, 3 - beta ^ 2} : Set ℝ)
  let L := IntermediateField.adjoin ℚ ({beta} : Set ℝ)
  have member : beta ∈ L := IntermediateField.mem_adjoin_of_mem ℚ (by simp)
  have eq : K = L := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact L.sub_mem (L.natCast_mem 2) member
      · obtain rfl := Set.mem_singleton_iff.mp ht
        exact L.sub_mem (L.natCast_mem 3) (L.pow_mem member 2)
    · apply IntermediateField.adjoin_le_iff.mpr
      intro t ht
      obtain rfl := Set.mem_singleton_iff.mp ht
      exact beta_mem_of_first_rate_mem K (IntermediateField.mem_adjoin_of_mem ℚ (by simp))
  change Module.finrank ℚ K = 3
  rw [eq]
  exact beta_adjoin_finrank

/-- Even the first selected rate excludes a quadratic real number field. -/
theorem no_quadratic_selected_rates (K : IntermediateField ℚ ℝ) (hK : Module.finrank ℚ K = 2)
    {r s : ℝ} (hr : r ∈ K) : ¬ (∀ q, 0 ≤ selectedResidual r s q) := by
  intro residual
  have rate := ((selected_rate_iff r s).mp residual).1
  rw [rate] at hr
  have le : IntermediateField.adjoin ℚ ({beta} : Set ℝ) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (beta_mem_of_first_rate_mem K hr))
  have dvd := IntermediateField.finrank_dvd_of_le_right le
  rw [beta_adjoin_finrank, hK] at dvd
  norm_num at dvd

private def capFactor : Piece → PsdFactor Aug :=
  ![⟨point 0 0 0 4, 1⟩,
    ⟨point 0 2 (3 / 2) (4 / 3),
      point 0 (point 0 1 (1 / 2) 0) (point 0 0 1 (-2 / 3)) (point 0 0 0 1)⟩,
    ⟨point 0 1 1 0, point 0 (point 0 1 1 (-1)) (point 0 0 1 2) (point 0 0 0 1)⟩]

theorem cap_checked (i : Piece) : checkPsd (cap - pieces i) (capFactor i) = true := by
  fin_cases i <;> decide +kernel

theorem common_cap (i : Piece) (q : Aug → ℝ) : eval (pieces i) q ≤ eval cap q :=
  eval_le_of_checkPsd (cap_checked i) q

theorem anchor_cap_residual (q : Aug → ℝ) :
    eval cap q - eval (pieces 0) q = 4 * q (.inr ()) ^ 2 := by
  rw [← eval_sub, show cap - pieces 0 = payoffForm 0 0 4 by decide +kernel]
  norm_num [eval, payoffForm, mulVec, dotProduct, Fintype.sum_sum_type]
  ring

def strictAnchorPoint : Aug → ℚ := point 0 1 0 0

theorem anchor_strict_activity :
    ∀ j : Piece, j ≠ 0 → evalRat (pieces j) strictAnchorPoint < evalRat (pieces 0) strictAnchorPoint := by
  decide +kernel

/-- The strict anchor witness gives an open subset of the full augmented space. -/
theorem anchor_active_has_interior :
    (interior {q : Aug → ℝ | ∀ j, eval (pieces j) q ≤ eval (pieces 0) q}).Nonempty := by
  let strict : Set (Aug → ℝ) := {q | eval (pieces 1) q < eval (pieces 0) q} ∩
    {q | eval (pieces 2) q < eval (pieces 0) q}
  have continuous_piece (i : Piece) : Continuous (eval (pieces i)) := by
    unfold eval
    fun_prop
  have opened : IsOpen strict :=
    (isOpen_lt (continuous_piece 1) (continuous_piece 0)).inter
      (isOpen_lt (continuous_piece 2) (continuous_piece 0))
  have included : strict ⊆ {q : Aug → ℝ | ∀ j, eval (pieces j) q ≤ eval (pieces 0) q} := by
    intro q h j
    have h₁ : eval (pieces 1) q ≤ eval (pieces 0) q := h.1.le
    have h₂ : eval (pieces 2) q ≤ eval (pieces 0) q := h.2.le
    fin_cases j
    · exact le_rfl
    · exact h₁
    · exact h₂
  refine ⟨fun i => (strictAnchorPoint i : ℝ), interior_maximal included opened ?_⟩
  constructor <;> simp only [Set.mem_setOf_eq, eval_cast_rat, Rat.cast_lt] <;>
    exact anchor_strict_activity _ (by decide)

/-- No nonzero linear form vanishes throughout the selected active set. -/
theorem anchor_forces_no_linear_equation (l : (Aug → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ q, (∀ j, eval (pieces j) q ≤ eval (pieces 0) q) → l q = 0) : l = 0 := by
  have included : {q : Aug → ℝ | ∀ j, eval (pieces j) q ≤ eval (pieces 0) q} ⊆
      (LinearMap.ker l : Set (Aug → ℝ)) := fun q active => LinearMap.mem_ker.mpr (h q active)
  exact LinearMap.ker_eq_top.mp (Submodule.eq_top_of_nonempty_interior' _
    (anchor_active_has_interior.mono (interior_mono included)))

def companionPoint : Aug → ℚ := point 0 (1 / 4) 0 1

/-- The first companion strictly wins with `F = -3/4`, so this local example
fails the full closed-active derivative condition even in mode one. -/
theorem companion_violation :
    checkRationalGeneratorViolation generator pieces 1 companionPoint = true ∧
    evalRat (pieces 0) companionPoint = -3 / 4 ∧
    evalRat (pieces 1) companionPoint = 9 / 8 ∧
    evalRat (pieces 2) companionPoint = -21 / 16 ∧
    -evalRat (generatorDerivative generator (pieces 1)) companionPoint = -3 / 4 ∧
    (∀ j : Piece, j ≠ 1 → evalRat (pieces j) companionPoint < evalRat (pieces 1) companionPoint) := by
  decide +kernel

theorem not_all_active_derivatives_nonpos :
    ¬ ∀ i q, (∀ j, eval (pieces j) q ≤ eval (pieces i) q) →
      eval (generatorDerivative generator (pieces i)) q ≤ 0 := by
  intro rows
  exact (activeGeneratorDerivatives_iff_no_rational_violation generator pieces).mp rows
    ⟨1, companionPoint, companion_violation.1⟩

end Max.OneModeCubicRateControls
