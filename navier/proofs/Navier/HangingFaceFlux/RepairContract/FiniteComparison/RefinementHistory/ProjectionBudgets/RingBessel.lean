import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.RingSynthesis
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Upper synthesis from levelwise physical Gram bounds

A weighted Schur estimate sums over the levels present in the finite family.
The hypotheses are row and column sums of absolute physical inner products. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem weighted_product (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2 * |a| * |b| ≤ a ^ 2 / u * v + b ^ 2 / v * u := by
  have sq := sq_nonneg (|a| * v - |b| * u)
  rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at sq
  apply (mul_le_mul_iff_right₀ (mul_pos hu hv)).mp
  field_simp [hu.ne', hv.ne']
  linarith only [sq]

/-- Weighted Schur test for synthesis in the given physical inner product. -/
theorem synthesis_of_weighted_rows (modes : ι → E) (weight : ι → ℝ)
    (positive : ∀ i, 0 < weight i) (B : ℝ)
    (rows : ∀ i, (∑ j, |inner ℝ (modes i) (modes j)| * weight j) ≤ B * weight i)
    (c : ι → ℝ) : ‖synthesis modes c‖ ^ 2 ≤ B * coeffSq c := by
  let G (i j : ι) := inner ℝ (modes i) (modes j)
  let T (i j : ι) := (c i ^ 2 / weight i) * (|G i j| * weight j)
  have bound (i j : ι) : 2 * (c i * c j * G i j) ≤ T i j + T j i := by
    have sym : G j i = G i j := real_inner_comm _ _
    calc
      _ ≤ |2 * (c i * c j * G i j)| := le_abs_self _
      _ = (2 * |c i| * |c j|) * |G i j| := by simp [abs_mul]; ring
      _ ≤ (c i ^ 2 / weight i * weight j + c j ^ 2 / weight j * weight i) * |G i j| :=
        mul_le_mul_of_nonneg_right (weighted_product _ _ _ _ (positive i) (positive j)) (abs_nonneg _)
      _ = _ := by dsimp [T]; rw [sym]; ring
  have gram : ‖synthesis modes c‖ ^ 2 = ∑ i, ∑ j, c i * c j * G i j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [synthesis, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_assoc, G]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (modes j) (modes i)]
  have row (i : ι) : ∑ j, T i j ≤ B * c i ^ 2 := by
    dsimp [T, G]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (c i ^ 2 / weight i) * (B * weight i) :=
        mul_le_mul_of_nonneg_left (rows i) (div_nonneg (sq_nonneg _) (positive i).le)
      _ = _ := by field_simp [(positive i).ne']
  have twice : 2 * ‖synthesis modes c‖ ^ 2 ≤ 2 * (B * coeffSq c) := by
    calc
      _ = ∑ i, ∑ j, 2 * (c i * c j * G i j) := by simp_rw [gram, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (T i j + T j i) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j
      _ = 2 * ∑ i, ∑ j, T i j := by
        simp only [Finset.sum_add_distrib, two_mul]
        rw [Finset.sum_comm (f := fun i j => T j i)]
      _ ≤ 2 * (B * coeffSq c) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2 : ℝ))
        rw [coeffSq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => row i
  linarith only [twice]

/-- Absolute Gram row sum into one level. Symmetry also makes it the corresponding
column sum when the fixed row is the finer mode. -/
def levelRow (modes : ι → E) (level : ι → ℕ) (i : ι) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => level j = k), |inner ℝ (modes i) (modes j)|

private theorem geometric_offsets {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (s : Finset ℕ)
    (offset : ℕ → ℕ) (injective : Set.InjOn offset ↑s) (positive : ∀ i ∈ s, 0 < offset i) :
    (∑ i ∈ s, q ^ offset i) ≤ q / (1 - q) := by
  let g (i : ℕ) := offset i - 1
  have inj : Set.InjOn g ↑s := by
    intro a ha b hb he
    apply injective ha hb
    have h₁ := positive a ha
    have h₂ := positive b hb
    dsimp [g] at he
    omega
  have term (i : ℕ) (hi : i ∈ s) : q ^ offset i = q * q ^ g i := by
    rw [← pow_succ', show g i + 1 = offset i from Nat.sub_add_cancel (positive i hi)]
  calc
    _ = q * ∑ i ∈ s, q ^ g i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl term
    _ = q * ∑ k ∈ s.image g, q ^ k := by rw [Finset.sum_image inj]
    _ ≤ q * ∑' k : ℕ, q ^ k := mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hq.le hq₁).sum_le_tsum _ (fun _ _ => pow_nonneg hq.le _)) hq.le
    _ = _ := by rw [tsum_geometric_of_lt_one hq.le hq₁, div_eq_mul_inv]

private def profile (A C q : ℝ) (j k : ℕ) : ℝ :=
  (if k = j then A else 0) + (if k < j then C * q ^ (j - k) else 0) +
    (if j < k then C * q ^ (k - j) else 0)

private theorem profile_sum (s : Finset ℕ) (j : ℕ) (hj : j ∈ s) (A C : ℝ) {q : ℝ}
    (hC : 0 ≤ C) (hq : 0 < q) (hq₁ : q < 1) :
    (∑ k ∈ s, profile A C q j k) ≤ A + 2 * C * (q / (1 - q)) := by
  have left := geometric_offsets hq hq₁ (s.filter (· < j)) (j - ·) (by
    intro a ha b hb he
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    dsimp at he
    omega) (fun k hk => Nat.sub_pos_of_lt (Finset.mem_filter.mp hk).2)
  have right := geometric_offsets hq hq₁ (s.filter (j < ·)) (· - j) (by
    intro a ha b hb he
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    dsimp at he
    omega) (fun k hk => Nat.sub_pos_of_lt (Finset.mem_filter.mp hk).2)
  unfold profile
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hj, if_true, ← Finset.sum_filter, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left left hC, mul_le_mul_of_nonneg_left right hC]

/-- A same-level bound `A`, coarse rows into a finer level bounded by `C`, and
fine columns into a coarser level bounded by `C (q²)^gap` give a depth-independent
synthesis constant. The finite family may omit any levels or individual hats. -/
theorem synthesis_of_level_rows (modes : ι → E) (level : ι → ℕ) {A C q : ℝ}
    (hC : 0 ≤ C) (hq : 0 < q) (hq₁ : q < 1) (same : ∀ i, levelRow modes level i (level i) ≤ A)
    (finer : ∀ i k, level i < k → levelRow modes level i k ≤ C)
    (coarser : ∀ i k, k < level i → levelRow modes level i k ≤ C * (q ^ 2) ^ (level i - k))
    (c : ι → ℝ) : ‖synthesis modes c‖ ^ 2 ≤ (A + 2 * C * (q / (1 - q))) * coeffSq c := by
  let levels := Finset.univ.image level
  apply synthesis_of_weighted_rows modes (fun i => q ^ level i) (fun i => pow_pos hq _) _ _ c
  intro i
  have each (k : ℕ) : levelRow modes level i k * q ^ k ≤
      q ^ level i * profile A C q (level i) k := by
    rcases lt_trichotomy k (level i) with hk | rfl | hk
    · have powEq : (q ^ 2) ^ (level i - k) * q ^ k = q ^ level i * q ^ (level i - k) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      calc
        _ ≤ (C * (q ^ 2) ^ (level i - k)) * q ^ k :=
          mul_le_mul_of_nonneg_right (coarser i k hk) (pow_nonneg hq.le _)
        _ = _ := by rw [mul_assoc, powEq]; simp [profile, hk, hk.ne, not_lt.mpr hk.le, mul_left_comm]
    · simpa [profile, mul_comm] using mul_le_mul_of_nonneg_right (same i) (pow_nonneg hq.le (level i))
    · have power : q ^ k = q ^ level i * q ^ (k - level i) := by
        rw [← pow_add, Nat.add_sub_of_le hk.le]
      calc
        _ ≤ C * q ^ k := mul_le_mul_of_nonneg_right (finer i k hk) (pow_nonneg hq.le _)
        _ = _ := by simp [profile, power, hk, hk.ne', not_lt.mpr hk.le, mul_left_comm]
  calc
    _ = ∑ k ∈ levels, ∑ j ∈ Finset.univ.filter (fun j => level j = k),
        |inner ℝ (modes i) (modes j)| * q ^ level j :=
      (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem level hj) _).symm
    _ = ∑ k ∈ levels, levelRow modes level i k * q ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [levelRow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    _ ≤ ∑ k ∈ levels, q ^ level i * profile A C q (level i) k := Finset.sum_le_sum fun k _ => each k
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (A + _)]
      exact mul_le_mul_of_nonneg_left
        (profile_sum levels _ (Finset.mem_image_of_mem level (Finset.mem_univ i)) A C hC hq hq₁)
        (pow_nonneg hq.le _)

/-- The geometric hypotheses for the dyadic family. They are stated directly on
the ambient physical Gram entries at each pair of levels. -/
structure DyadicGramBounds (modes : ι → E) (level : ι → ℕ) : Prop where
  same : ∀ i, levelRow modes level i (level i) ≤ 16 / 3
  finer : ∀ i k, level i < k → levelRow modes level i k ≤ 8
  coarser : ∀ i k, k < level i → levelRow modes level i k ≤ 8 * (1 / 2 : ℝ) ^ (level i - k)

/-- The upper synthesis bound obtained by summing the dyadic geometric series. -/
def dyadicB : ℝ := 16 / 3 + 16 * (1 + Real.sqrt 2)

theorem dyadicB_lt_44 : dyadicB < 44 := by
  have h : Real.sqrt 2 < 17 / 12 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold dyadicB
  linarith only [h]

theorem DyadicGramBounds.synthesis_bound {modes : ι → E} {level : ι → ℕ}
    (h : DyadicGramBounds modes level) (c : ι → ℝ) : ‖synthesis modes c‖ ^ 2 ≤ dyadicB * coeffSq c := by
  let q := (Real.sqrt 2)⁻¹
  have rpos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have rlarge : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hq : 0 < q := inv_pos.mpr rpos
  have hq₁ : q < 1 := (inv_lt_one₀ rpos).2 rlarge
  have square : q ^ 2 = 1 / 2 := by rw [show q = (Real.sqrt 2)⁻¹ from rfl, inv_pow, root]; norm_num
  have series : q / (1 - q) = 1 + Real.sqrt 2 := by
    apply (div_eq_iff (sub_pos.mpr hq₁).ne').2
    dsimp [q]
    field_simp [rpos.ne']
    nlinarith only [root]
  have upper := synthesis_of_level_rows modes level (by norm_num : (0 : ℝ) ≤ 8) hq hq₁ h.same h.finer
    (fun i k hk => by rw [square]; exact h.coarser i k hk) c
  rw [series] at upper
  convert upper using 1
  unfold dyadicB
  ring

theorem DyadicGramBounds.synthesis_44 {modes : ι → E} {level : ι → ℕ}
    (h : DyadicGramBounds modes level) (c : ι → ℝ) : ‖synthesis modes c‖ ^ 2 ≤ 44 * coeffSq c :=
  (h.synthesis_bound c).trans (mul_le_mul_of_nonneg_right dyadicB_lt_44.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem dyadic_ratio_eq : dyadicB / fiveKappa = (64 + 48 * Real.sqrt 2) / (7 - Real.sqrt 5) := by
  unfold dyadicB fiveKappa
  rw [div_div_eq_mul_div]
  ring

/-- The coefficient is strictly below 28. The displacement inequality itself permits
equality when all edits have zero physical loss. -/
theorem dyadic_ratio_lt_28 : (64 + 48 * Real.sqrt 2) / (7 - Real.sqrt 5) < 28 := by
  rw [← dyadic_ratio_eq]
  apply (div_lt_iff₀ fiveKappa_pos).2
  have h : Real.sqrt 5 < 16 / 7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold fiveKappa
  linarith only [h, dyadicB_lt_44]

variable [DecidableEq ι] {modes : ι → E} {x : ℕ → E} {n : ℕ}

/-- The exact ratio of the levelwise synthesis constant to the sharp five-slot lower bound. -/
theorem StencilHistory.endpoint_le_level_ratio (h : StencilHistory modes x n) {level : ι → ℕ}
    (g : DyadicGramBounds modes level) :
    ‖x 0 - x n‖ ^ 2 ≤ ((64 + 48 * Real.sqrt 2) / (7 - Real.sqrt 5)) * squaredLoss x n := by
  have hb : 0 ≤ dyadicB := by unfold dyadicB; positivity
  rw [← dyadic_ratio_eq]
  exact h.endpoint_le_sharp hb g.synthesis_bound

/-- Finite histories satisfying the deletion, slot and level-Gram premises have a
uniform physical budget and a strict sign certificate, including the necessary loss
for crossing a prescribed negative margin under a unit observation. -/
theorem StencilHistory.dyadic_certificate (h : StencilHistory modes x n) {level : ι → ℕ}
    (g : DyadicGramBounds modes level) :
    ‖x 0 - x n‖ ^ 2 ≤ 28 * squaredLoss x n ∧
      ∀ (row : E →L[ℝ] ℝ), 0 < row (x 0) →
        (‖row‖ ^ 2 * (28 * squaredLoss x n) < row (x 0) ^ 2 → 0 < row (x n)) ∧
        (‖row‖ = 1 → ∀ b : ℝ, 0 ≤ b → row (x n) ≤ -b → (row (x 0) + b) ^ 2 / 28 ≤ squaredLoss x n) :=
  ⟨h.endpoint_le_28 g.synthesis_44, fun row initial =>
    ⟨h.positive_of_margin g.synthesis_44 row initial, fun unit _ hb final =>
      h.reversal_loss g.synthesis_44 row unit initial hb final⟩⟩

/-- A unit physical probe tests both endpoints in the same inner product. -/
theorem StencilHistory.unit_probe (h : StencilHistory modes x n) {level : ι → ℕ}
    (g : DyadicGramBounds modes level) (p : E) (hp : ‖p‖ = 1) (initial : 0 < inner ℝ p (x 0)) :
    (28 * squaredLoss x n < inner ℝ p (x 0) ^ 2 → 0 < inner ℝ p (x n)) ∧
      (∀ b : ℝ, 0 ≤ b → inner ℝ p (x n) ≤ -b →
        (inner ℝ p (x 0) + b) ^ 2 / 28 ≤ squaredLoss x n) := by
  obtain ⟨safe, reverse⟩ := (h.dyadic_certificate g).2 (innerSL ℝ p) initial
  have unit := (innerSL_apply_norm ℝ p).trans hp
  exact ⟨fun margin => safe (by simpa only [unit, one_pow, one_mul, innerSL_apply_apply] using margin),
    reverse unit⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks
