import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.Basic

/-! Length-independent displacement for a fixed finite library. At its first visit,
each label follows a prefix that omits it. Induction on the number of visited labels
controls the distance from the initial state to each visited set. A joint regularity
bound gives a common nearby field, whose distance cannot increase during the history. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E]

/-- A common bound on every subfamily. Individual nearby points can be replaced
by one simultaneous feasible point at distance at most `K * r`. -/
def SubfamilyRegular (A : ι → Set E) (library : Finset ι) (K : ℝ) : Prop :=
  ∀ (s : Finset ι), s ⊆ library → ∀ (u : E) (r : ℝ), 0 ≤ r →
    (∀ j ∈ s, ∃ v ∈ A j, ‖u - v‖ ≤ r) →
    ∃ z, (∀ j ∈ s, z ∈ A j) ∧ ‖u - z‖ ≤ K * r

/-- Displacement factor for a word drawn from at most this many labels. -/
def libraryFactor (K : ℝ) (m : ℕ) : ℝ :=
  Nat.rec 0 (fun _ previous => 2 * K * (previous + 1)) m

@[simp] theorem libraryFactor_zero (K : ℝ) : libraryFactor K 0 = 0 := rfl

@[simp] theorem libraryFactor_succ (K : ℝ) (m : ℕ) :
    libraryFactor K (m + 1) = 2 * K * (libraryFactor K m + 1) := rfl

theorem libraryFactor_nonneg {K : ℝ} (hK : 0 ≤ K) (m : ℕ) : 0 ≤ libraryFactor K m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [libraryFactor_succ]; positivity

/-- Bounding each step suffices, independently of word length, under subfamily
regularity and the distance-decrease property of orthogonal projection. -/
theorem displacement_le_of_subfamilyRegular (A : ι → Set E) (library : Finset ι) {K δ : ℝ}
    (hK : 0 ≤ K) (regular : SubfamilyRegular A library K) (hδ : 0 ≤ δ)
    (label : ℕ → ι) (x : ℕ → E) (n : ℕ) (allowed : ∀ i < n, label i ∈ library)
    (enters : ∀ i < n, x (i + 1) ∈ A (label i))
    (decreases : ∀ i < n, ∀ z ∈ A (label i), ‖x (i + 1) - z‖ ≤ ‖x i - z‖)
    (small : ∀ i < n, ‖x i - x (i + 1)‖ ≤ δ) :
    ‖x 0 - x n‖ ≤ libraryFactor K library.card * δ := by
  classical
  let used (k : ℕ) := (Finset.range k).image label
  have mem_used {j : ι} {k : ℕ} : j ∈ used k ↔ ∃ i < k, label i = j := by
    simp only [used, Finset.mem_image, Finset.mem_range]
  have allowed' {k : ℕ} (hk : k ≤ n) : used k ⊆ library := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_used.mp hj
    exact allowed i (hi.trans_le hk)
  have prefixBound (m : ℕ) : ∀ k ≤ n, (used k).card ≤ m →
      ‖x 0 - x k‖ ≤ libraryFactor K m * δ := by
    induction m with
    | zero =>
      intro k _ hc
      have hk : k = 0 := by
        by_contra hk
        have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
        have hm : label 0 ∈ used k := mem_used.mpr ⟨0, Nat.pos_of_ne_zero hk, rfl⟩
        simp only [he, Finset.notMem_empty] at hm
      simp [hk]
    | succ m ih =>
      intro k hk hc
      have near (j : ι) (hj : j ∈ used k) :
          ∃ v ∈ A j, ‖x 0 - v‖ ≤ (libraryFactor K m + 1) * δ := by
        have seen := mem_used.mp hj
        let firstVisit := Nat.find seen
        have hfirst : firstVisit < k ∧ label firstVisit = j := Nat.find_spec seen
        have before : used firstVisit ⊆ (used k).erase j := by
          intro b hb
          obtain ⟨i, hi, rfl⟩ := mem_used.mp hb
          refine Finset.mem_erase.mpr ⟨?_, mem_used.mpr ⟨i, hi.trans hfirst.1, rfl⟩⟩
          exact fun he => Nat.find_min seen hi ⟨hi.trans hfirst.1, he⟩
        have fewer : (used firstVisit).card ≤ m := by
          have lt := (Finset.card_le_card before).trans_lt (Finset.card_erase_lt_of_mem hj)
          omega
        have hfn := hfirst.1.trans_le hk
        refine ⟨x (firstVisit + 1), hfirst.2 ▸ enters firstVisit hfn, ?_⟩
        calc ‖x 0 - x (firstVisit + 1)‖
              ≤ ‖x 0 - x firstVisit‖ + ‖x firstVisit - x (firstVisit + 1)‖ := norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ libraryFactor K m * δ + δ := add_le_add (ih firstVisit hfn.le fewer) (small firstVisit hfn)
          _ = _ := by ring
      obtain ⟨z, hz, bound⟩ := regular (used k) (allowed' hk) (x 0) _
        (mul_nonneg (by linarith only [libraryFactor_nonneg hK m]) hδ) near
      have closer : ∀ t ≤ k, ‖x t - z‖ ≤ ‖x 0 - z‖ := by
        intro t
        induction t with
        | zero => exact fun _ => le_rfl
        | succ t iht =>
          intro ht
          have htk : t < k := by omega
          exact (decreases t (htk.trans_le hk) z (hz _ (mem_used.mpr ⟨t, htk, rfl⟩))).trans
            (iht htk.le)
      calc ‖x 0 - x k‖ ≤ ‖x 0 - z‖ + ‖z - x k‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ (K * ((libraryFactor K m + 1) * δ)) + K * ((libraryFactor K m + 1) * δ) := by
          rw [norm_sub_rev z]
          exact add_le_add bound ((closer k le_rfl).trans bound)
        _ = _ := by rw [libraryFactor_succ]; ring
  exact prefixBound library.card n le_rfl (Finset.card_le_card (allowed' le_rfl))

/-- The sum of squared losses bounds every single step, so the checked library
factor also bounds the squared endpoint displacement with no step-count factor. -/
theorem displacement_sq_le_of_subfamilyRegular (A : ι → Set E) (library : Finset ι) {K : ℝ}
    (hK : 0 ≤ K) (regular : SubfamilyRegular A library K)
    (label : ℕ → ι) (x : ℕ → E) (n : ℕ) (allowed : ∀ i < n, label i ∈ library)
    (enters : ∀ i < n, x (i + 1) ∈ A (label i))
    (decreases : ∀ i < n, ∀ z ∈ A (label i), ‖x (i + 1) - z‖ ≤ ‖x i - z‖) :
    ‖x 0 - x n‖ ^ 2 ≤ libraryFactor K library.card ^ 2 * squaredLoss x n := by
  have hloss : 0 ≤ squaredLoss x n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := displacement_le_of_subfamilyRegular A library hK regular (Real.sqrt_nonneg (squaredLoss x n))
    label x n allowed enters decreases (fun i hi => Real.le_sqrt_of_sq_le <|
      Finset.single_le_sum (fun j (_ : j ∈ Finset.range n) => sq_nonneg ‖x j - x (j + 1)‖)
        (Finset.mem_range.mpr hi))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (libraryFactor_nonneg hK _) (Real.sqrt_nonneg _))).2 h
  rwa [mul_pow, Real.sq_sqrt hloss] at hs

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets
