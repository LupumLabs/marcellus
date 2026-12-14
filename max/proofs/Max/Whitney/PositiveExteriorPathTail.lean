import Max.Whitney.PositiveExteriorPathModel
import Mathlib.Algebra.Field.GeomSum

/-! The supported exterior path factor and its optimal squared error in the full original residual metric. -/

namespace Max.PositiveExteriorPath

set_option autoImplicit false
noncomputable section

open PassiveExteriorFamily (energy euclidean scalarMetric)

variable {n : ℕ} [NeZero n]

theorem factor_supported (F : Path n) (h : ℕ) : (factor F h).comp (mask h) = factor F h := by
  apply LinearMap.ext
  intro r
  rw [LinearMap.comp_apply, factor_apply, factor_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have kept := Finset.mem_range.mp hj
  by_cases actual : j < n
  · simp [read, reader, actual, kept]
  · simp [read_of_ge F _ (le_of_not_gt actual)]

/-- The finite boundary identity, with the root convention and terminal zero included. -/
theorem boundary_remainder (F : Path n) (h : ℕ) (x : State n) :
    LocalResidualTarget.remainder (defect F) target (factor F h) x =
      (1 / 2) * alpha F h * read F x h .a := by
  have telescoping : ∑ j ∈ Finset.range h, alpha F j * read F (defect F x) j .a =
      read F x 0 .a - alpha F h * read F x h .a := by
    induction h with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, read_defect_active, alpha_succ]
      ring
  rw [LocalResidualTarget.remainder_apply, target_read F, factor_apply, telescoping]
  ring

/-- Solving the complete active chain gives an identity on compatible full residuals. -/
theorem full_factor (F : Path n) (x : State n) : target x = factor F n (defect F x) := by
  have eq := boundary_remainder F n x
  rw [read_of_ge F x le_rfl, mul_zero, LocalResidualTarget.remainder_apply] at eq
  exact sub_eq_zero.mp eq

/-- The omitted contribution is exactly the signed functional of all unseen active rows. -/
theorem suffix_remainder (F : Path n) (h : ℕ) (x : State n) :
    LocalResidualTarget.remainder (defect F) target (factor F h) x =
      (1 / 2) * ∑ j ∈ Finset.Ico h n, alpha F j * read F (defect F x) j .a := by
  by_cases hh : h ≤ n
  · rw [LocalResidualTarget.remainder_apply, full_factor F x, factor_apply, factor_apply,
      Finset.sum_Ico_eq_sub _ hh, mul_sub]
  · rw [boundary_remainder, read_of_ge F x (le_of_not_ge hh),
      Finset.Ico_eq_empty_of_le (le_of_not_ge hh)]
    simp

/-- Finite subsets of the distinct active rows have squared energy bounded by the
unit metric on all three original rows of every vertex. -/
theorem read_energy_le (F : Path n) (s : Finset ℕ) (r : State n) :
    ∑ j ∈ s, (read F r j .a)^2 ≤ energy r := by
  let kept := s.filter (· < n)
  have trim : ∑ j ∈ kept, (read F r j .a)^2 = ∑ j ∈ s, (read F r j .a)^2 := by
    apply Finset.sum_filter_of_ne
    intro j _ h
    contrapose! h
    simp [read_of_ge F r h]
  rw [← trim]
  calc
    _ ≤ ∑ j ∈ Finset.range n, (read F r j .a)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    _ = ∑ j : Fin n, r (j, port F j .a)^2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [read_fin]
    _ ≤ _ := by
      rw [energy_blocks F]
      exact Finset.sum_le_sum fun j _ =>
        (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Exact squared norm of the omitted active coefficient vector, in physical unit metrics. -/
def tailGain (F : Path n) (h : ℕ) : ℝ := (1 / 4) * ∑ j ∈ Finset.Ico h n, (alpha F j)^2

theorem tailGain_nonneg (F : Path n) (h : ℕ) : 0 ≤ tailGain F h :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem signed_sum_bound (F : Path n) (s : Finset ℕ) (r : State n) :
    ((1 / 2) * ∑ j ∈ s, alpha F j * read F r j .a)^2 ≤
      ((1 / 4) * ∑ j ∈ s, (alpha F j)^2) * energy r := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (alpha F) (fun j => read F r j .a)
  have included := mul_le_mul_of_nonneg_left (read_energy_le F s r)
    (Finset.sum_nonneg (s := s) (fun j _ => sq_nonneg (alpha F j)))
  calc
    _ = (1 / 4) * (∑ j ∈ s, alpha F j * read F r j .a)^2 := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cs.trans included) (by norm_num)

/-- The supported prefix attains the exact finite suffix Gram bound. -/
theorem sharp_tail (F : Path n) (h : ℕ) :
    LocalResidualTarget.HasTail euclidean scalarMetric (defect F) target (mask h)
      (factor F h) (tailGain F h) := by
  refine ⟨PassiveExteriorFamily.euclidean_metric, PassiveExteriorFamily.scalar_metric,
    factor_supported F h, tailGain_nonneg F h, fun x => ?_⟩
  rw [PassiveExteriorFamily.scalarMetric_apply, ← sq, suffix_remainder,
    PassiveExteriorFamily.euclidean_self]
  exact signed_sum_bound F (Finset.Ico h n) (defect F x)

private theorem half_sq_pow (j : ℕ) : ((1 / 2 : ℝ)^j)^2 = (1 / 4 : ℝ)^j := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem alpha_sq_bound (F : Path n) (j : ℕ) : (alpha F j)^2 ≤ (1 / 4 : ℝ)^j := by
  rw [← sq_abs, ← half_sq_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (alpha_bound F j) 2

private theorem interval_gain_bound (F : Path n) (h k : ℕ) :
    (1 / 4) * ∑ j ∈ Finset.Ico h k, (alpha F j)^2 ≤ (1 / 4 : ℝ)^h / 3 := by
  by_cases hh : h ≤ k
  · have each := Finset.sum_le_sum (s := Finset.Ico h k) (fun j _ => alpha_sq_bound F j)
    have geometric := geom_sum_Ico_mul_neg (1 / 4 : ℝ) hh
    linarith only [each, geometric, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hh)]
    simp only [Finset.sum_empty, mul_zero]
    positivity

theorem tailGain_bound (F : Path n) (h : ℕ) : tailGain F h ≤ (1 / 4 : ℝ)^h / 3 :=
  interval_gain_bound F h n

theorem tail_of_gain_le (F : Path n) (h : ℕ) {g : ℝ} (le_gain : tailGain F h ≤ g) :
    LocalResidualTarget.HasTail euclidean scalarMetric (defect F) target (mask h) (factor F h) g := by
  have sharp := sharp_tail F h
  refine ⟨sharp.residualMetric, sharp.targetMetric, sharp.support, sharp.gainNonneg.trans le_gain,
    fun x => (sharp.bound x).trans (mul_le_mul_of_nonneg_right le_gain ?_)⟩
  rw [PassiveExteriorFamily.euclidean_self]
  exact PassiveExteriorFamily.energy_nonneg _

theorem uniform_tail (F : Path n) (h : ℕ) :
    LocalResidualTarget.HasTail euclidean scalarMetric (defect F) target (mask h)
      (factor F h) (((1 / 2 : ℝ)^h)^2) := by
  apply tail_of_gain_le
  rw [half_sq_pow]
  exact (tailGain_bound F h).trans (by
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) h])

/-- Evaluation gain charges arbitrary perturbations on the entire original residual space. -/
theorem evaluation_gain (F : Path n) (h : ℕ) (r : State n) :
    (factor F h r)^2 ≤ (1 / 3) * energy r := by
  rw [factor_apply]
  apply (signed_sum_bound F (Finset.range h) r).trans
  apply mul_le_mul_of_nonneg_right _ (PassiveExteriorFamily.energy_nonneg _)
  simpa using interval_gain_bound F 0 h

/-- The exact optimal squared gain is strictly positive at every proper prefix. -/
theorem tailGain_pos (F : Path n) {h : ℕ} (hh : h < n) : 0 < tailGain F h := by
  apply mul_pos (by norm_num)
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨h, Finset.mem_Ico.mpr ⟨le_rfl, hh⟩, sq_pos_of_ne_zero (alpha_ne_zero F hh)⟩

/-- Unnormalized compatible witness for optimality. Its physical entries vanish in the
prefix, and the remaining active values are exactly the signed path products. -/
def unseen (F : Path n) (h : ℕ) : State n :=
  activeOnly F (fun j => if h ≤ j.val then alpha F j.val else 0)

theorem unseen_mask (F : Path n) (h : ℕ) : mask h (unseen F h) = 0 := by
  funext i
  by_cases kept : i.1.val < h
  · simp [mask_apply, kept, unseen, activeOnly, not_le.mpr kept]
  · simp [mask_apply, kept]

private theorem filter_tail (h n : ℕ) :
    (Finset.range n).filter (h ≤ ·) = Finset.Ico h n := by
  ext j
  simp [and_comm]

theorem unseen_energy (F : Path n) (h : ℕ) :
    energy (unseen F h) = ∑ j ∈ Finset.Ico h n, (alpha F j)^2 := by
  rw [unseen, energy_activeOnly, ← filter_tail, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

theorem sharp_witness (F : Path n) (h : ℕ) :
    ∃ x, defect F x = unseen F h ∧ mask h (defect F x) = 0 ∧
      target x = (1 / 2) * energy (defect F x) := by
  obtain ⟨x, hx⟩ := active_preimage F (fun j => if h ≤ j.val then alpha F j.val else 0)
  change defect F x = unseen F h at hx
  have invisible : mask h (defect F x) = 0 := hx ▸ unseen_mask F h
  refine ⟨x, hx, invisible, ?_⟩
  rw [← LocalResidualTarget.remainder_eq_of_invisible (T := target) (factor_supported F h) invisible,
    suffix_remainder, hx, unseen_energy]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨lower, upper⟩ := Finset.mem_Ico.mp hj
  have value : read F (unseen F h) j .a = alpha F j := by
    change read F _ (⟨j, upper⟩ : Fin n).val .a = _
    rw [read_fin, unseen, activeOnly_apply]
    simp [lower]
  rw [value, sq]

/-- Every supported factor has at least the displayed gain, even on rank-deficient paths. -/
theorem optimal_gain (F : Path n) (h : ℕ) {W : State n →ₗ[ℝ] ℝ} {g : ℝ}
    (bound : LocalResidualTarget.HasTail euclidean scalarMetric (defect F) target (mask h) W g) :
    tailGain F h ≤ g := by
  by_cases hh : h < n
  · obtain ⟨x, hx, invisible, output⟩ := sharp_witness F h
    have obstruction := bound.invisible_bound invisible
    rw [PassiveExteriorFamily.scalarMetric_apply, PassiveExteriorFamily.euclidean_self, output, hx,
      unseen_energy] at obstruction
    have positive := tailGain_pos F hh
    unfold tailGain at positive ⊢
    have total_pos : 0 < ∑ j ∈ Finset.Ico h n, (alpha F j)^2 := by linarith only [positive]
    apply le_of_mul_le_mul_right (a := ∑ j ∈ Finset.Ico h n, (alpha F j)^2) _ total_pos
    linarith only [obstruction]
  · simpa [tailGain, Finset.Ico_eq_empty hh] using bound.gainNonneg

theorem no_exact_prefix (F : Path n) {h : ℕ} (hh : h < n) :
    ¬ ∃ W, LocalResidualTarget.HasTail euclidean scalarMetric (defect F) target (mask h) W 0 := by
  rintro ⟨W, bound⟩
  exact (not_le.mpr (tailGain_pos F hh)) (optimal_gain F h bound)

/-- A unit residual on the vertex's actual physical active row. -/
def unitActive (F : Path n) (j : Fin n) : State n :=
  activeOnly F (fun k => if k = j then 1 else 0)

theorem unit_active_witness (F : Path n) (j : Fin n) :
    ∃ x, defect F x = unitActive F j ∧ energy (defect F x) = 1 ∧
      target x = alpha F j.val / 2 ∧ ∀ h ≤ j.val, mask h (defect F x) = 0 := by
  obtain ⟨x, hx⟩ := active_preimage F (fun k => if k = j then 1 else 0)
  change defect F x = unitActive F j at hx
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rw [hx, unitActive, energy_activeOnly]
    simp [ite_pow]
  · rw [full_factor F x, factor_apply, ← Fin.sum_univ_eq_sum_range, hx, unitActive]
    simp [mul_ite, div_eq_inv_mul]
  · intro h hj
    rw [hx]
    funext i
    by_cases hi : i.1.val < h
    · have ne : i.1 ≠ j := by intro eq; have := congrArg Fin.val eq; omega
      simp [mask_apply, hi, unitActive, activeOnly, ne]
    · simp [mask_apply, hi]

/-- At constant edge magnitude the optimum is an exact finite geometric series.
The signs, swaps and weak coefficients can still vary independently. -/
theorem tailGain_half_edges (F : Path n) (half : ∀ j, |F.edge j| = 1 / 2)
    {h : ℕ} (hh : h ≤ n) :
    tailGain F h = ((1 / 4 : ℝ)^h / 3) * (1 - (1 / 4 : ℝ)^(n - h)) := by
  have weights (j : ℕ) (hj : j < n) : (alpha F j)^2 = (1 / 4 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have real_edge : j < n - 1 := by omega
      have edge_abs : |coeff F j| = 1 / 2 := by simp [coeff, real_edge, half]
      have edge_sq : (coeff F j)^2 = 1 / 4 := by rw [← sq_abs, edge_abs]; norm_num
      rw [alpha_succ, mul_pow, ih (by omega), edge_sq, pow_succ]
  have sum := Finset.sum_congr (s₁ := Finset.Ico h n) rfl
    (fun j hj => weights j (Finset.mem_Ico.mp hj).2)
  have geo := geom_sum_Ico_mul_neg (1 / 4 : ℝ) hh
  have add_exponents : (1 / 4 : ℝ)^n = (1 / 4 : ℝ)^h * (1 / 4 : ℝ)^(n-h) := by
    rw [← pow_add, Nat.add_sub_of_le hh]
  rw [add_exponents] at geo
  rw [tailGain, sum]
  linarith only [geo]

/-- Signed transport from boundary vertex `h` to a forcing row `j ≥ h`. -/
def arcWeight (F : Path n) (h j : ℕ) : ℝ := ∏ i ∈ Finset.Ico h j, coeff F i

private theorem alpha_mul_arc (F : Path n) {h j : ℕ} (hj : h ≤ j) :
    alpha F h * arcWeight F h j = alpha F j := Finset.prod_range_mul_prod_Ico _ hj

private theorem arc_bound (F : Path n) (h j : ℕ) :
    |arcWeight F h j| ≤ (1 / 2 : ℝ)^(j-h) := by
  rw [arcWeight, Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ Finset.Ico h j, (1 / 2 : ℝ) :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => coeff_bound F i)
    _ = _ := by simp

/-- Response of the boundary state to all original exterior forcing coordinates. -/
def boundaryResponse (F : Path n) (h : ℕ) : State n →ₗ[ℝ] ℝ :=
  ∑ j ∈ Finset.Ico h n, arcWeight F h j • reader F j .a

theorem boundaryResponse_apply (F : Path n) (h : ℕ) (r : State n) :
    boundaryResponse F h r = ∑ j ∈ Finset.Ico h n, arcWeight F h j * read F r j .a := by
  simp [boundaryResponse, read, LinearMap.sum_apply, smul_eq_mul]

theorem forced_boundary (F : Path n) (h : ℕ) (x : State n) :
    read F x h .a = boundaryResponse F h (defect F x) := by
  rw [boundaryResponse_apply]
  by_cases actual : h < n
  · have split_weight : ∑ j ∈ Finset.Ico h n, alpha F j * read F (defect F x) j .a =
        alpha F h * ∑ j ∈ Finset.Ico h n, arcWeight F h j * read F (defect F x) j .a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← mul_assoc, alpha_mul_arc F (Finset.mem_Ico.mp hj).1]
    have identity := (boundary_remainder F h x).symm.trans (suffix_remainder F h x)
    rw [split_weight] at identity
    apply mul_left_cancel₀ (alpha_ne_zero F actual)
    linarith only [identity]
  · simp [read_of_ge F x (le_of_not_gt actual), Finset.Ico_eq_empty actual]

theorem boundaryResponse_gain (F : Path n) (h : ℕ) (r : State n) :
    (boundaryResponse F h r)^2 ≤ (4 / 3) * energy r := by
  have cap : ∑ j ∈ Finset.Ico h n, (arcWeight F h j)^2 ≤ 4 / 3 := calc
    _ ≤ ∑ j ∈ Finset.Ico h n, (1 / 4 : ℝ)^(j-h) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs, ← half_sq_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (arc_bound F h j) 2
    _ = ∑ j ∈ Finset.range (n-h), (1 / 4 : ℝ)^j := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp
    _ ≤ _ := by
      have geo := geom_sum_mul_neg (1 / 4 : ℝ) (n-h)
      linarith only [geo, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (n-h)]
  rw [boundaryResponse_apply]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul cap (read_energy_le F _ r) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

private theorem pair_activeOnly (F : Path n) (z : Fin n → ℝ) (r : State n) :
    euclidean (activeOnly F z) r = ∑ j, z j * r (j, port F j .a) := by
  change ∑ i, activeOnly F z i * r i = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have ports : (Finset.univ : Finset Port) = {.a, .b, .c} := by decide
  rw [ports]
  cases bit : F.swapped j <;> simp [activeOnly, port, bit, exchange]

private theorem pair_unseen (F : Path n) (h : ℕ) (r : State n) :
    euclidean (unseen F h) r = ∑ j ∈ Finset.Ico h n, alpha F j * read F r j .a := by
  rw [unseen, pair_activeOnly, ← filter_tail, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : h ≤ j.val <;> simp [hj]

/-- The single target-adjoint column in the full original physical row space. -/
def tailAdjoint (F : Path n) (h : ℕ) : ℝ →ₗ[ℝ] State n :=
  LinearMap.toSpanSingleton ℝ _ ((1 / 2 : ℝ) • unseen F h)

theorem tailAdjoint_identity (F : Path n) (h : ℕ) (z : ℝ) (x : State n) :
    euclidean (tailAdjoint F h z) (defect F x) =
      scalarMetric z (LocalResidualTarget.remainder (defect F) target (factor F h) x) := by
  rw [tailAdjoint, LinearMap.toSpanSingleton_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_left, pair_unseen, PassiveExteriorFamily.scalarMetric_apply,
    suffix_remainder]

theorem tailAdjoint_gram (F : Path n) (h : ℕ) (z : ℝ) :
    euclidean (tailAdjoint F h z) (tailAdjoint F h z) = tailGain F h * scalarMetric z z := by
  simp only [tailAdjoint, LinearMap.toSpanSingleton_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, PassiveExteriorFamily.euclidean_self, unseen_energy,
    PassiveExteriorFamily.scalarMetric_apply, tailGain]
  ring

end
end Max.PositiveExteriorPath

/-- info: 'Max.PositiveExteriorPath.sharp_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.sharp_tail

/-- info: 'Max.PositiveExteriorPath.uniform_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.uniform_tail

/-- info: 'Max.PositiveExteriorPath.optimal_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.optimal_gain

/-- info: 'Max.PositiveExteriorPath.tailAdjoint_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.tailAdjoint_identity
