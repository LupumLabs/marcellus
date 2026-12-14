import Max.Whitney.PositiveExteriorPathRecord

/-! Exact unit-metric path controls for the two physical layouts in the report's rational replay. -/

namespace Max.PositiveExteriorPath.Controls

set_option autoImplicit false
noncomputable section

open PassiveExteriorFamily (energy euclidean scalarMetric)

private def fixture {n : ℕ} [NeZero n] (swaps negatives : ℕ → Bool) (root : swaps 0 = false)
    (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) : Path n where
  swapped j := swaps j.val
  root_swap := by simpa only [Fin.val_zero] using root
  edge j := if negatives j.val then -(1 / 2) else 1 / 2
  edge_ne j := by split <;> norm_num
  edge_bound j := by split <;> norm_num
  weak j := if j.val ≤ 10 then 1 else δ
  weak_nonneg j := by split <;> first | exact lo | norm_num
  weak_le_one j := by split <;> first | exact hi | norm_num
  root_weak := by simp

/-- The two 14-vertex fixtures have remote weak parameters `1/64` and `0`. -/
def path14 (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) : Path 14 :=
  fixture (fun j => decide (j = 11 ∨ j = 13)) (fun j => decide (j = 12)) (by decide) δ lo hi

/-- The 17-vertex singular fixture changes the remote physical ports and seam signs. -/
def path17 : Path 17 :=
  fixture (fun j => decide (j = 12 ∨ j = 14 ∨ j = 16)) (fun j => decide (j = 11 ∨ j = 14))
    (by decide) 0 (by norm_num) (by norm_num)

/-- All ten observed vertices and their active halo column use the original unswapped frame. -/
def record : PrefixRecord 10 := ⟨fun _ => false, fun _ => 1 / 2, fun _ => 1⟩

private theorem fixture_fits {n : ℕ} [NeZero n] (enough : 10 < n) (swaps negatives : ℕ → Bool)
    (root : swaps 0 = false) (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (bits : ∀ j < 11, swaps j = false) (signs : ∀ j < 10, negatives j = false) :
    record.Fits (fixture swaps negatives root δ lo hi) enough := by
  constructor
  · intro j
    exact (bits _ j.isLt).symm
  · intro j
    have inside : j.val < n - 1 := by have := j.isLt; omega
    simp [record, coeff, fixture, inside, signs j j.isLt]
  · intro j
    have inside := Nat.le_of_lt j.isLt
    simp [record, fixture, inside]

theorem fits14 (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    record.Fits (path14 δ lo hi) (by decide) := by
  apply fixture_fits
  · intro j hj
    simp
    omega
  · intro j hj
    simp
    omega

theorem fits17 : record.Fits path17 (by decide) := by
  apply fixture_fits
  · intro j hj
    simp
    omega
  · intro j hj
    simp
    omega

private theorem fixture_half {n : ℕ} [NeZero n] (swaps negatives : ℕ → Bool)
    (root : swaps 0 = false) (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) (j : Fin (n - 1)) :
    |(fixture swaps negatives root δ lo hi).edge j| = 1 / 2 := by
  unfold fixture
  dsimp
  split <;> norm_num

theorem squared_tail14 (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    tailGain (path14 δ lo hi) 10 = 85 / 268435456 := by
  rw [tailGain_half_edges (path14 δ lo hi) (fun j => fixture_half _ _ _ _ _ _ j) (by decide : 10 ≤ 14)]
  norm_num

theorem squared_tail17 : tailGain path17 10 = 5461 / 17179869184 := by
  rw [tailGain_half_edges path17 (fun j => fixture_half _ _ _ _ _ _ j) (by decide : 10 ≤ 17)]
  norm_num

private theorem recorded_tolerance {n : ℕ} [NeZero n] (F : Path n) (enough : 10 < n)
    (admitted : record.Fits F enough) :
    LocalResidualTarget.HasTail euclidean scalarMetric (defect F) target (mask 10)
      (record.localFactor.comp (PrefixRecord.observation enough)) ((1 / 1000)^2) := by
  rw [PrefixRecord.factor_matches record F enough admitted]
  apply tail_of_gain_le
  exact (tailGain_bound F 10).trans (by norm_num)

/-- One map on the same 30 retained physical rows certifies both ambient dimensions,
also when the 14-vertex fixture reaches its singular endpoint. -/
theorem common_record_tolerance (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    LocalResidualTarget.HasTail euclidean scalarMetric (defect (path14 δ lo hi)) target (mask 10)
      (record.localFactor.comp (PrefixRecord.observation (by decide : 10 < 14))) ((1 / 1000)^2) ∧
    LocalResidualTarget.HasTail euclidean scalarMetric (defect path17) target (mask 10)
      (record.localFactor.comp (PrefixRecord.observation (by decide : 10 < 17))) ((1 / 1000)^2) :=
  ⟨recorded_tolerance _ _ (fits14 δ lo hi), recorded_tolerance _ _ fits17⟩

/-- Nine retained vertices fail the same tolerance for every supported factor. -/
theorem nine_refuted14 (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    ¬ ∃ W, LocalResidualTarget.HasTail euclidean scalarMetric (defect (path14 δ lo hi)) target
      (mask 9) W ((1 / 1000)^2) := by
  rintro ⟨_, tail⟩
  have lower := optimal_gain _ _ tail
  rw [tailGain_half_edges (path14 δ lo hi) (fun j => fixture_half _ _ _ _ _ _ j)
    (by decide : 9 ≤ 14)] at lower
  norm_num at lower

/-- Explicit compatible unit residual read by none of the ten retained vertices. -/
theorem unseen14 (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) : ∃ x,
    defect (path14 δ lo hi) x = unitActive (path14 δ lo hi) (10 : Fin 14) ∧
      energy (defect (path14 δ lo hi) x) = 1 ∧ target x = 1 / 2048 ∧
      mask 10 (defect (path14 δ lo hi) x) = 0 := by
  obtain ⟨x, unit, e, t, m⟩ := unit_active_witness (path14 δ lo hi) (⟨10, by decide⟩ : Fin 14)
  refine ⟨x, unit, e, ?_, m 10 le_rfl⟩
  have edges : ∀ j ∈ Finset.range 10, coeff (path14 δ lo hi) j = 1 / 2 :=
    fun j hj => ((fits14 δ lo hi).edges ⟨j, Finset.mem_range.mp hj⟩).symm
  change target x = alpha (path14 δ lo hi) 10 / 2 at t
  rw [t, alpha, Finset.prod_eq_pow_card edges, Finset.card_range]
  norm_num

theorem remote_axes (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) :
    port (path14 δ lo hi) (11 : Fin 14) .a = .c ∧ port (path14 δ lo hi) (11 : Fin 14) .c = .a ∧
    port path17 (11 : Fin 17) .a = .a ∧ port path17 (11 : Fin 17) .c = .c ∧
    (path14 δ lo hi).weak (11 : Fin 14) = δ ∧ path17.weak (11 : Fin 17) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end Max.PositiveExteriorPath.Controls

/-- info: 'Max.PositiveExteriorPath.Controls.common_record_tolerance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.Controls.common_record_tolerance

/-- info: 'Max.PositiveExteriorPath.Controls.nine_refuted14' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositiveExteriorPath.Controls.nine_refuted14
