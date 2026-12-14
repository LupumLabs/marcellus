import Max.Whitney.WhitneyTwoRunRationalData

/-! # Invariant rational covers at independent integer depths

A row-stochastic matrix advances each five-vertex peripheral tail. Every finite
depth keeps positive weight at the actual anchor power. For a two-run word the
fan-1 anchor may depend on the selected fan-3 vertex, independently of chronology.
-/

namespace Max.WhitneyTwoRunRationalCover

open Matrix
open WhitneyFiniteReturnControls (Gram)
open WhitneyReturnRuns
open WhitneyReturnFanSpectrum (T)
open WhitneyReturnFanTransfer (transfer Coord)
open RemeshingWhitneyControls (realMat)
open WhitneyTwoRunRationalData

set_option autoImplicit false
noncomputable section

theorem turn_eq (p : Peripheral) : realMat (turn p) = T p := by
  rw [turn, mulᵣ_eq]
  cases p
  · exact (RemeshingWhitneyControls.realMat_mul _ _).trans WhitneyReturnFanSpectrum.T_one.symm
  · exact (RemeshingWhitneyControls.realMat_mul _ _).trans WhitneyReturnFanSpectrum.T_three.symm

theorem enter_eq (p : Peripheral) :
    Matrix.toLinAlgEquiv' (realMat (enter p)) = transfer (.outer p) .center := by cases p <;> rfl

theorem leave_eq (p : Peripheral) :
    Matrix.toLinAlgEquiv' (realMat (leave p)) = transfer .center (.outer p) := by cases p <;> rfl

theorem bridge_eq (p : Peripheral) (b : Bridge) :
    Matrix.toLinAlgEquiv' (realMat (bridge p b)) = transfer.bridge p b := by
  cases b with
  | direct => rw [direct_eq]; rfl
  | throughCenter =>
    simp only [bridge, mulᵣ_eq, RemeshingWhitneyControls.realMat_mul, map_mul, LinearTransfer.bridge]
    rw [enter_eq, leave_eq]
    rfl

/-- A finite tail has a positive contribution from the actual anchor, even at
arbitrarily large finite depths. -/
theorem tailPower_mix (p : Peripheral) (deep : Bool) (n : ℕ) :
    ∃ w : Fin 5 → ℚ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ 0 < w 4 ∧
      turn p ^ (anchor deep + n) = ∑ j, w j • tailVertex p deep j := by
  induction n with
  | zero =>
    refine ⟨fun j => if j = 4 then 1 else 0, fun j => by positivity, by simp, by simp, ?_⟩
    simp [ite_smul, anchor_eq]
  | succ n ih =>
    obtain ⟨w, hw, hsum, hpos, hpow⟩ := ih
    obtain ⟨hw', hsum', hpos'⟩ := weights_ok deep
    let w' := fun i => ∑ j, w j * weights deep j i
    refine ⟨w', fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hw' j i), ?_, ?_, ?_⟩
    · change ∑ i, ∑ j, w j * weights deep j i = _
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum', mul_one, hsum]
    · exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (hw' j 4))
        ⟨4, Finset.mem_univ 4, mul_pos hpos hpos'⟩
    · rw [← Nat.add_assoc, pow_succ', hpow, Finset.mul_sum]
      simp only [Algebra.mul_smul_comm, step_eq, Finset.smul_sum, smul_smul, w', Finset.sum_smul]
      exact Finset.sum_comm

theorem realMat_sum {ι : Type*} [Fintype ι] (w : ι → ℚ) (M : ι → Gram) :
    realMat (∑ i, w i • M i) = ∑ i, (w i : ℝ) • realMat (M i) := by
  change (Rat.castHom ℝ).mapMatrix (∑ i, w i • M i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Matrix.map_smul' (Rat.castHom ℝ) (w i) (M i) (map_mul _)

/-- The five rational vertices cover every real physical peripheral power from depth zero. -/
theorem power_mem_coarseHull (p : Peripheral) (n : ℕ) :
    T p ^ n ∈ convexHull ℝ (Set.range fun j => realMat (tailVertex p false j)) := by
  obtain ⟨w, hw, hs, _, e⟩ := tailPower_mix p false n
  change turn p ^ (0 + n) = _ at e
  rw [Nat.zero_add] at e
  apply mem_convexHull_of_exists_fintype (fun j => (w j : ℝ))
    (fun j => realMat (tailVertex p false j))
    (fun i => by exact_mod_cast hw i) (by exact_mod_cast hs) (fun i => Set.mem_range_self i)
  rw [← realMat_sum, ← e, ← turn_eq]
  change (Rat.castHom ℝ).mapMatrix ((turn p) ^ n) = _
  rw [map_pow]
  rfl

/-- The fan-1 run uses the larger prefix precisely on the fixed fan-3 endpoint. -/
theorem firstPower_mix (j : Fin 5) (n : ℕ) :
    ∃ w : FirstIndex j → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      turn .one ^ n = ∑ i, w i • firstVertex j i := by
  by_cases hn : n < anchor (deepAt j)
  · let k := Fin.castAdd 5 (⟨n, hn⟩ : Fin (anchor (deepAt j)))
    refine ⟨fun i => if i = k then 1 else 0, fun i => by positivity, by simp, ?_⟩
    calc
      _ = firstVertex j k := by
        change _ = firstVertex j (Fin.castAdd 5 (⟨n, hn⟩ : Fin (anchor (deepAt j))))
        rw [firstVertex, Fin.addCases_left, powR_eq]
      _ = _ := by simp [ite_smul]
  · have hle := Nat.le_of_not_gt hn
    obtain ⟨w, hw, hs, _, e⟩ := tailPower_mix .one (deepAt j) (n - anchor (deepAt j))
    rw [Nat.add_sub_of_le hle] at e
    let W : FirstIndex j → ℚ := Fin.addCases (fun _ => 0) w
    refine ⟨W, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [W, hw]
    · simp [W, Fin.sum_univ_add, hs]
    · rw [e]
      simp [W, Fin.sum_univ_add, firstVertex]

theorem product_mix_first {ι : Type*} [Fintype ι] (p : Peripheral) (b : Bridge)
    (w : ι → ℚ) (M : ι → Gram) (V : Gram) :
    product p b (∑ i, w i • M i) V = ∑ i, w i • product p b (M i) V := by
  cases p <;> simp only [product, mulᵣ_eq, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

theorem product_mix_three {ι : Type*} [Fintype ι] (p : Peripheral) (b : Bridge)
    (w : ι → ℚ) (M : ι → Gram) (V : Gram) :
    product p b V (∑ i, w i • M i) = ∑ i, w i • product p b V (M i) := by
  cases p <;> simp only [product, mulᵣ_eq, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

abbrev LeafIndex := (j : Fin 5) × FirstIndex j

/-- Adaptive independent mixtures for either chronology and either bridge. Some
positive weight always reaches a strict fan-3 anchor leaf for each finite pair. -/
theorem twoPower_mix (p : Peripheral) (b : Bridge) (n₁ n₃ : ℕ) :
    ∃ w : LeafIndex → ℚ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∃ k, 0 < w k ∧ strictLeaf k.1 k.2 = true) ∧
      product p b (turn .one ^ n₁) (turn .three ^ n₃) =
        ∑ k, w k • leaf p b k.1 k.2 := by
  obtain ⟨v, hv, hvs, hv4, h3⟩ := tailPower_mix .three false n₃
  change turn .three ^ (0+n₃) = _ at h3
  rw [Nat.zero_add] at h3
  choose u hu hus h1 using fun j => firstPower_mix j n₁
  let w := fun k : LeafIndex => v k.1 * u k.1 k.2
  refine ⟨w, fun k => mul_nonneg (hv _) (hu _ _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [w, ← Finset.mul_sum, hus, mul_one, hvs]
  · have pos : 0 < ∑ i, u 4 i := by rw [hus]; norm_num
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hu 4 i)).mp pos
    exact ⟨⟨4, i⟩, mul_pos hv4 hi, by simp [strictLeaf]⟩
  · rw [h3, product_mix_three, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j, product_mix_first, Finset.smul_sum]
    simp only [smul_smul, w, leaf]

end

end Max.WhitneyTwoRunRationalCover
