import Max.Remeshing.RemeshingProjectionReadBudget

/-! # Closed endpoint reads and fixed-input projection budgets

The physical displacement and loss use the actual chronological word. The
centered-grid bounds take the starting decomposition, orthogonality, and
target containment as geometric premises.
-/

namespace Max.RemeshingClosedInstrument

open RemeshingProjectionCycle RemeshingProjectionReadBudget
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An instrument can be projected onto the base space when both endpoints are fixed. -/
theorem closed_read_eq (base : Projection H) (w : List (Projection H)) (g v : H)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v) :
    ⟪g, wordMap w v - v⟫_ℝ = ⟪base g, wordMap w v - v⟫_ℝ := by
  rw [base.symmetric g (wordMap w v - v), show base (wordMap w v - v) =
    base (wordMap w v) - base v from base.toLinearMap.map_sub _ _, start, finish]

private theorem common_inner_eq (w : List (Projection H)) (q v : H)
    (common : ∀ p ∈ w, p q = q) :
    ⟪q, wordMap w v⟫_ℝ = ⟪q, v⟫_ℝ := by
  rw [real_inner_comm (wordMap w v) q, wordMap_reverse_inner,
    wordMap_fixes w.reverse q (fun p hp => common p (by simpa using hp)), real_inner_comm]

/-- A field fixed by every actual target has zero signed endpoint change. -/
theorem read_eq_sub_common (w : List (Projection H)) (g q v : H)
    (common : ∀ p ∈ w, p q = q) :
    ⟪g, wordMap w v - v⟫_ℝ = ⟪g - q, wordMap w v - v⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right q, common_inner_eq w q v common, sub_self, sub_zero]

theorem closed_read_eq_sub_common (base : Projection H) (w : List (Projection H)) (g q v : H)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v)
    (common : ∀ p ∈ w, p q = q) :
    ⟪g, wordMap w v - v⟫_ℝ = ⟪base g - q, wordMap w v - v⟫_ℝ :=
  (closed_read_eq base w g v start finish).trans (read_eq_sub_common w (base g) q v common)

/-- The budget for the endpoint representative counts every actual target in the word. -/
theorem closed_read_le (base : Projection H) (w : List (Projection H)) (g v : H)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤ Real.sqrt (readBudget w (base g)) * Real.sqrt (2 * loss w v) := by
  rw [closed_read_eq base w g v start finish]
  exact signed_read_le w (base g) v

/-- Subtracting a common field preserves each target residual of the instrument. -/
theorem readBudget_sub_common (w : List (Projection H)) (g q : H)
    (common : ∀ p ∈ w, p q = q) :
    readBudget w (g - q) = readBudget w g := by
  unfold readBudget
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [show p (g - q) = p g - p q from p.toLinearMap.map_sub _ _, common p hp,
    sub_sub_sub_cancel_right]

theorem readBudget_le_of_common (w : List (Projection H)) (g q : H)
    (common : ∀ p ∈ w, p q = q) :
    readBudget w g ≤ (w.length : ℝ) * ‖g - q‖ ^ 2 := by
  simpa using readBudget_le_of_approximants w g (fun _ => q) common

/-- A single common approximant gives a loss-scaled bound with one charge per target. -/
theorem closed_read_le_of_common (base : Projection H) (w : List (Projection H)) (g q v : H)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v)
    (common : ∀ p ∈ w, p q = q) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤
      Real.sqrt ((w.length : ℝ) * ‖base g - q‖ ^ 2) * Real.sqrt (2 * loss w v) :=
  (closed_read_le base w g v start finish).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (readBudget_le_of_common w (base g) q common))
      (Real.sqrt_nonneg _))

private theorem word_displacement_le (w : List (Projection H)) (v : H)
    {R : ℝ} (radius : ‖v‖ ≤ R) :
    ‖wordMap w v - v‖ ≤ 2 * R := calc
  _ ≤ ‖wordMap w v‖ + ‖v‖ := norm_sub_le _ _
  _ ≤ R + R := add_le_add ((wordMap_contraction w v).trans radius) radius
  _ = _ := by ring

/-- A common field controls drift on a bounded input independently of route length. -/
theorem common_read_le_bounded (w : List (Projection H)) (g q v : H)
    (common : ∀ p ∈ w, p q = q) {R : ℝ} (radius : ‖v‖ ≤ R) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤ 2 * R * ‖g - q‖ := by
  rw [read_eq_sub_common w g q v common]
  calc
    _ ≤ ‖g - q‖ * ‖wordMap w v - v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖g - q‖ * (2 * R) :=
      mul_le_mul_of_nonneg_left (word_displacement_le w v radius) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem closed_read_le_bounded (base : Projection H) (w : List (Projection H)) (g q v : H)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v)
    (common : ∀ p ∈ w, p q = q) {R : ℝ} (radius : ‖v‖ ≤ R) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤ 2 * R * ‖base g - q‖ := by
  rw [closed_read_eq base w g v start finish]
  exact common_read_le_bounded w (base g) q v common radius

/-- The reverse word is the adjoint in the physical inner product. -/
theorem common_reverse_le (w : List (Projection H)) (g q : H)
    (common : ∀ p ∈ w, p q = q) :
    ‖wordMap w.reverse g - g‖ ≤ 2 * ‖g - q‖ := by
  have fixed := wordMap_fixes w.reverse q (fun p hp => common p (by simpa using hp))
  have displacement : wordMap w.reverse g - g = wordMap w.reverse (g - q) - (g - q) := by
    rw [map_sub, fixed, sub_sub_sub_cancel_right]
  rw [displacement]
  exact word_displacement_le w.reverse (g - q) le_rfl

/-- The fixed input as instrument measures both twice the loss and the squared displacement. -/
theorem fixed_input_identity (w : List (Projection H)) (v : H) :
    2 * loss w v + ‖wordMap w v - v‖ ^ 2 = 2 * ⟪v, v - wordMap w v⟫_ℝ := by
  rw [word_loss, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm (wordMap w v) v]
  ring

/-- Summed distances of the initial field to the actual targets control the entire route. -/
theorem fixed_input_comparison (w : List (Projection H)) (v : H) :
    let A := readBudget w v
    let δ := 2 * loss w v
    let e := ‖wordMap w v - v‖ ^ 2
    δ + e ≤ 2 * Real.sqrt (A * δ) ∧ δ ≤ 4 * A ∧ e ≤ A ∧
      2 * Real.sqrt (A * δ) ≤ 4 * A := by
  intro A δ e
  have A_nonneg : 0 ≤ A := readBudget_nonnegative w v
  have δ_nonneg : 0 ≤ δ := mul_nonneg (by norm_num) (loss_nonnegative w v)
  have e_nonneg : 0 ≤ e := sq_nonneg _
  have read := signed_read_le w v v
  have read_flip : |⟪v, wordMap w v - v⟫_ℝ| = |⟪v, v - wordMap w v⟫_ℝ| := by
    rw [← neg_sub v (wordMap w v), inner_neg_right, abs_neg]
  rw [read_flip] at read
  have comparison : δ + e ≤ 2 * (Real.sqrt A * Real.sqrt δ) := by
    change 2 * loss w v + ‖wordMap w v - v‖ ^ 2 ≤ _
    rw [fixed_input_identity]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans read) (by norm_num)
  have δ_root_sq := Real.sq_sqrt δ_nonneg
  have A_root_sq := Real.sq_sqrt A_nonneg
  have displacement : e ≤ A := by
    nlinarith only [comparison, δ_root_sq, A_root_sq, sq_nonneg (Real.sqrt δ - Real.sqrt A)]
  have root : Real.sqrt δ ≤ 2 * Real.sqrt A := by
    by_contra! larger
    have positive : 0 < Real.sqrt δ := (mul_nonneg (by norm_num) (Real.sqrt_nonneg A)).trans_lt larger
    have mul_lt := mul_lt_mul_of_pos_left larger positive
    nlinarith only [comparison, δ_root_sq, e_nonneg, mul_lt]
  have loss_bound : δ ≤ 4 * A := by
    have bound := (sq_le_sq₀ (Real.sqrt_nonneg δ)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg A))).mpr root
    rw [mul_pow, δ_root_sq, A_root_sq] at bound
    norm_num at bound
    exact bound
  rw [Real.sqrt_mul A_nonneg]
  refine ⟨comparison, loss_bound, displacement, ?_⟩
  have upper := mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg A)
  nlinarith only [upper, A_root_sq]

section Cells

variable {C : Type*}

private theorem norm_sum_sq_of_pairwise (cells : Finset C) (f : C → H)
    (orthogonal : (cells : Set C).Pairwise (fun c d => ⟪f c, f d⟫_ℝ = 0)) :
    ‖∑ c ∈ cells, f c‖ ^ 2 = ∑ c ∈ cells, ‖f c‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [inner_sum]
  calc
    _ = ⟪f c, f c⟫_ℝ := Finset.sum_eq_single c
      (fun d hd hdc => orthogonal hc hd hdc.symm) (fun h => (h hc).elim)
    _ = _ := real_inner_self_eq_norm_sq _

private theorem centered_scale_sq (n : ℕ) :
    (1 / (6 * (n : ℝ) ^ 2)) ^ 2 = 1 / (36 * (n : ℝ) ^ 4) := by
  rw [div_pow, mul_pow, ← pow_mul]
  norm_num

/-- The constant field and inactive centered hats form a common field with an exact error. -/
theorem active_cell_common_field [DecidableEq C]
    (base : Projection H) (w : List (Projection H)) (g q : H) (n : ℕ)
    (cells active : Finset C) (subset : active ⊆ cells) (hat : C → H)
    (centered : base g = q - (1 / (6 * (n : ℝ) ^ 2)) • ∑ c ∈ cells, hat c)
    (unit : ∀ c ∈ active, ‖hat c‖ = 1)
    (orthogonal : (active : Set C).Pairwise (fun c d => ⟪hat c, hat d⟫_ℝ = 0))
    (constant : ∀ p ∈ base :: w, p q = q)
    (inactive : ∀ p ∈ base :: w, ∀ c ∈ cells \ active, p (hat c) = hat c) :
    ∃ qA : H, (∀ p ∈ base :: w, p qA = qA) ∧
      ‖base g - qA‖ ^ 2 = (active.card : ℝ) / (36 * (n : ℝ) ^ 4) := by
  let scale : ℝ := 1 / (6 * (n : ℝ) ^ 2)
  let qA := q - scale • ∑ c ∈ cells \ active, hat c
  refine ⟨qA, ?_, ?_⟩
  · intro p hp
    have sum_fixed : p.toLinearMap (∑ c ∈ cells \ active, hat c) =
        ∑ c ∈ cells \ active, hat c := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun c hc => inactive p hp c hc
    change p.toLinearMap (q - scale • ∑ c ∈ cells \ active, hat c) = qA
    rw [map_sub, map_smul, constant p hp, sum_fixed]
  · have split : (∑ c ∈ cells \ active, hat c) + ∑ c ∈ active, hat c =
        ∑ c ∈ cells, hat c := Finset.sum_sdiff subset
    have difference : base g - qA = -(scale • ∑ c ∈ active, hat c) := by
      change base g - (q - scale • ∑ c ∈ cells \ active, hat c) = _
      change base g = q - scale • ∑ c ∈ cells, hat c at centered
      rw [centered, ← split, smul_add]
      abel
    have hats_norm : ‖∑ c ∈ active, hat c‖ ^ 2 = (active.card : ℝ) := by
      rw [norm_sum_sq_of_pairwise active hat orthogonal]
      calc
        _ = ∑ _c ∈ active, (1 : ℝ) :=
          Finset.sum_congr rfl fun c hc => by rw [unit c hc, one_pow]
        _ = _ := by simp
    rw [difference, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hats_norm]
    change (1 / (6 * (n : ℝ) ^ 2)) ^ 2 * _ = _
    rw [centered_scale_sq]
    ring

/-- The count-based loss bound and length-independent read bound for active cells. -/
theorem active_cell_read_le [DecidableEq C]
    (base : Projection H) (w : List (Projection H)) (g q v : H) (n : ℕ)
    (cells active : Finset C) (subset : active ⊆ cells) (hat : C → H)
    (centered : base g = q - (1 / (6 * (n : ℝ) ^ 2)) • ∑ c ∈ cells, hat c)
    (unit : ∀ c ∈ active, ‖hat c‖ = 1)
    (orthogonal : (active : Set C).Pairwise (fun c d => ⟪hat c, hat d⟫_ℝ = 0))
    (constant : ∀ p ∈ base :: w, p q = q)
    (inactive : ∀ p ∈ base :: w, ∀ c ∈ cells \ active, p (hat c) = hat c)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤
        Real.sqrt ((w.length : ℝ) * (active.card : ℝ) / (36 * (n : ℝ) ^ 4)) *
          Real.sqrt (2 * loss w v) ∧
      ∀ {R : ℝ}, ‖v‖ ≤ R →
        |⟪g, wordMap w v - v⟫_ℝ| ≤ R * Real.sqrt (active.card : ℝ) / (3 * (n : ℝ) ^ 2) := by
  obtain ⟨qA, fixed, error⟩ :=
    active_cell_common_field base w g q n cells active subset hat centered unit orthogonal
      constant inactive
  have common : ∀ p ∈ w, p qA = qA := fun p hp => fixed p (List.mem_cons_of_mem _ hp)
  constructor
  · have bound := closed_read_le_of_common base w g qA v start finish common
    rwa [error, ← mul_div_assoc] at bound
  · intro R radius
    have bound := closed_read_le_bounded base w g qA v start finish common radius
    have error_norm : ‖base g - qA‖ = Real.sqrt (active.card : ℝ) / (6 * (n : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (base g - qA)), error, Real.sqrt_div (by positivity)]
      rw [show (36 : ℝ) * (n : ℝ) ^ 4 = (6 * (n : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [error_norm] at bound
    refine bound.trans_eq ?_
    rw [show (6 : ℝ) * (n : ℝ) ^ 2 = 2 * (3 * (n : ℝ) ^ 2) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Each occurrence in the chronological list contributes its own approximation error. -/
theorem readBudget_eq_sum_targets (w : List (Projection H)) (g : H) :
    readBudget w g = ∑ j : Fin w.length, ‖g - w[j] g‖ ^ 2 := by
  rw [readBudget, ← List.ofFn_getElem_eq_map w (fun p => ‖g - p g‖ ^ 2), List.sum_ofFn]
  rfl

/-- Displacements are compared to the initial centered hat at every actual target. The
admissibility and orthogonality premises refer to the physical projectors and fields. -/
theorem displaced_hat_readBudget_le
    (base : Projection H) (w : List (Projection H)) (g q : H) (n : ℕ)
    (cells : Finset C) (hat : C → H) (targetHat : Fin w.length → C → H)
    (ε : Fin w.length → C → ℝ)
    (centered : base g = q - (1 / (6 * (n : ℝ) ^ 2)) • ∑ c ∈ cells, hat c)
    (admissible : ∀ j : Fin w.length,
      w[j] (q - (1 / (6 * (n : ℝ) ^ 2)) • ∑ c ∈ cells, targetHat j c) =
        q - (1 / (6 * (n : ℝ) ^ 2)) • ∑ c ∈ cells, targetHat j c)
    (orthogonal : ∀ j, (cells : Set C).Pairwise (fun c d =>
      ⟪hat c - targetHat j c, hat d - targetHat j d⟫_ℝ = 0))
    (displacement : ∀ j c, c ∈ cells → ‖hat c - targetHat j c‖ ^ 2 ≤ 6 * ε j c) :
    readBudget w (base g) ≤ (∑ j : Fin w.length, ∑ c ∈ cells, ε j c) / (6 * (n : ℝ) ^ 4) := by
  have target_bound (j : Fin w.length) :
      ‖base g - w[j] (base g)‖ ^ 2 ≤ (∑ c ∈ cells, ε j c) / (6 * (n : ℝ) ^ 4) := by
    let scale : ℝ := 1 / (6 * (n : ℝ) ^ 2)
    let approximant := q - scale • ∑ c ∈ cells, targetHat j c
    have best := w[j].residual_le_of_fixed (base g) approximant (admissible j)
    have difference : base g - approximant = -(scale • ∑ c ∈ cells, (hat c - targetHat j c)) := by
      change base g - (q - scale • ∑ c ∈ cells, targetHat j c) = _
      change base g = q - scale • ∑ c ∈ cells, hat c at centered
      rw [centered, Finset.sum_sub_distrib, smul_sub]
      abel
    calc
      _ ≤ ‖base g - approximant‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr best
      _ = (1 / (36 * (n : ℝ) ^ 4)) * ∑ c ∈ cells, ‖hat c - targetHat j c‖ ^ 2 := by
        rw [difference, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_sum_sq_of_pairwise cells _ (orthogonal j)]
        rw [show scale ^ 2 = 1 / (36 * (n : ℝ) ^ 4) from centered_scale_sq n]
      _ ≤ (1 / (36 * (n : ℝ) ^ 4)) * ∑ c ∈ cells, 6 * ε j c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc => displacement j c hc)
          (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum, show (36 : ℝ) * (n : ℝ) ^ 4 = 6 * (6 * (n : ℝ) ^ 4) by ring,
          one_div, mul_inv_rev]
        ring
  rw [readBudget_eq_sum_targets]
  calc
    _ ≤ ∑ j : Fin w.length, (∑ c ∈ cells, ε j c) / (6 * (n : ℝ) ^ 4) :=
      Finset.sum_le_sum fun j _ => target_bound j
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

end Cells

end Max.RemeshingClosedInstrument
