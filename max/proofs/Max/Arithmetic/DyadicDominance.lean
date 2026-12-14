import Max.Arithmetic.DyadicRestriction
import Max.Arithmetic.DyadicThreeSlope

/-!. One common slope suffices for the complete three-branch family.
The first block supplies the strict prefix gap. -/

namespace Max.Arithmetic.DyadicThreeSlope

open DyadicExchange DyadicThresholdCertificates InterpolationJetRank Finset
open DyadicBlock (blockDepth)

set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V d k : ℕ} {g U : ℤ}

/-- The exact common depth, including the factorials from the free variable. -/
def prefixDepth (K : ℕ) (g U : ℤ) :=
  DyadicBlockSplit.depth K (fun n => blockDepth n g U)

theorem prefix_iff (hg : g ≠ 0) (hu : 1 < U) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Bound rows g U k ↔ k ≤ prefixDepth K g U := by
  rw [reorder rows hr]
  exact DyadicBlockSplit.threshold g U K _ (fun _ _ _ _ => DyadicBlock.bound_iff hg hu) k

theorem prefix_le (K d : ℕ) (hg : Odd g) (hu : 1 < U) :
    prefixDepth K g U ≤ prefixDepth K (g ^ (2 ^ d : ℕ)) U := by
  unfold prefixDepth DyadicBlockSplit.depth
  apply sum_le_sum
  exact fun _ _ => Nat.add_le_add_right (DyadicBlock.iterate _ d hg hu) _

private lemma sum_choose (K : ℕ) :
    ∑ j : Fin K, (K - j.val).choose 2 = (K + 1).choose 3 := by
  induction K with
  | zero => simp [show Nat.choose 1 3 = 0 by decide]
  | succ K ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    exact (Nat.choose_succ_succ (K + 1) 2).symm

private lemma row_cost (K d : ℕ) :
    ∑ i : Row K 3, d * i.2.1.val = d * (3 * (K + 1).choose 3) := by
  rw [Fintype.sum_sigma, ← sum_choose, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  exact DyadicBlock.degree_sum _ _

/-- On the full triangular family the row cost is cubic. After paying
it, every remaining bit is exactly a threshold at the powered slope. -/
theorem restricted_iff (K d k : ℕ) (g U : ℤ) :
    (∀ x y z : Row K 3 → ℕ, (2 : ℤ) ^ (d * (3 * (K + 1).choose 3) + k) ∣
      (DyadicBlockSplit.full g U (fun j => 2 ^ d * x j) y z).det) ↔
    Bound (K := K) id (g ^ (2 ^ d : ℕ)) U k := by
  rw [reorder id Function.bijective_id]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  let M := DyadicBlockSplit.full (g ^ (2 ^ d : ℕ)) U x y z
  have he : DyadicBlockSplit.full g U (fun j => 2 ^ d * x j) y z =
      Matrix.of fun i j => (2 : ℤ) ^ (d * i.2.1.val) * M i j := by
    ext i j
    simp only [M, DyadicBlockSplit.full, Matrix.of_apply, DyadicEvaluation.entry, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_mul, mul_assoc]
  rw [he, Matrix.det_mul_column, prod_pow_eq_pow_sum, row_cost, pow_add,
    Int.mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (d * (3 * (K + 1).choose 3)) ≠ 0)]

theorem cubic_bound (K d : ℕ) (hg : Odd g) (hu : 1 < U) (x y z : Row K 3 → ℕ) :
    (2 : ℤ) ^ (d * (3 * (K + 1).choose 3) + prefixDepth K g U) ∣
      (DyadicBlockSplit.full g U (fun j => 2 ^ d * x j) y z).det := by
  have hne : g ≠ 0 := by obtain ⟨a, ha⟩ := hg; omega
  exact (restricted_iff K d _ g U).mpr
    ((prefix_iff (pow_ne_zero _ hne) hu id Function.bijective_id _).mpr
      (prefix_le K d hg hu)) x y z

private lemma generator_gt (d : ℕ) : 1 < perturbation d :=
  one_lt_pow₀ (show (1 : ℤ) < 9 by decide) (by positivity)

/-- No depth cutoff or affine separator is required. -/
theorem universal_nine (hv : 3 ≤ V) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ Bound rows 9 (perturbation (V - 3)) k := by
  rw [sweep_iff hv rows hr]
  refine ⟨fun h => h ⟨0, Nat.zero_lt_succ _⟩, fun h d => ?_⟩
  have hu := generator_gt (V - 3)
  rw [prefix_iff (by decide) hu rows hr] at h
  exact (prefix_iff (by have := generator_gt d.val; omega) hu rows hr k).mpr
    (h.trans (prefix_le K d.val (by decide : Odd (9 : ℤ)) hu))

/-- Any perturbation of the prescribed depth may be used for the replay. -/
theorem universal_prefix (hv : 3 ≤ V) (hu : 1 < U) (he : depth (U - 1) = V)
    (rows : ι → Row K 3) (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ k ≤ prefixDepth K 9 U := by
  rw [universal_nine hv rows hr, prefix_iff (by decide) (generator_gt _) rows hr]
  suffices ∀ n, blockDepth n 9 (perturbation (V - 3)) = blockDepth n 9 U by
    simp only [prefixDepth, this]
  intro n
  have eq (t : ℕ) : t ≤ blockDepth n 9 (perturbation (V - 3)) ↔ t ≤ blockDepth n 9 U := by
    rw [← DyadicBlock.bound_iff (by decide) (generator_gt _), ← DyadicBlock.bound_iff (by decide) hu]
    apply DyadicBlock.congr
    intro x q
    unfold DyadicBlock.unit
    have h : Odd ((9 : ℤ) ^ x) := (show Odd (9 : ℤ) by decide).pow
    rw [DyadicLinearCoset.powers (by omega) (generator_depth hv) h,
      DyadicLinearCoset.powers (by omega) he h]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

private lemma first (hd : d + 3 ≤ V) (hu : 1 < U) (he : depth (U - 1) = V) :
    blockDepth 1 (perturbation d) U = 3 * (d + 3) + 1 := by
  have hg : depth (perturbation d - 1) = ((d + 3 : ℕ) : ℕ∞) := by
    simpa using generator_depth (V := d + 3) (by omega)
  have hmod {a : ℤ} {s : ℕ} (hs : d + 3 ≤ s) (ha : depth (a - 1) = s) :
      a ≡ 1 [ZMOD 2 ^ (d + 3)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, pow_dvd_iff_le_emultiplicity, ← depth_eq, ha, ENat.coe_le_coe]
    exact hs
  have eq (t : ℕ) : t ≤ blockDepth 1 (perturbation d) U ↔ t ≤ 3 * (d + 3) + 1 := by
    rw [← DyadicBlock.bound_iff (by have := generator_gt d; omega) hu]
    exact DyadicBlock.one (by omega) (hmod le_rfl hg) (hmod hd he) (.inl hg)
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

/-- The first block pays three bits per step, even outside the active range
as long as the new slope depth is at most V. -/
theorem prefix_gap (hk : 0 < K) (hd : d + 3 ≤ V) (hu : 1 < U)
    (he : depth (U - 1) = V) :
    prefixDepth K 9 U + 3 * d ≤ prefixDepth K (perturbation d) U := by
  let last : Fin K := ⟨K - 1, by omega⟩
  have hlast : K - last.val = 1 := by simp [last]; omega
  unfold prefixDepth DyadicBlockSplit.depth
  rw [← sum_erase_add _ _ (mem_univ last), ← sum_erase_add univ
    (fun j : Fin K => blockDepth (K - j.val) (perturbation d) U +
      (K - j.val) * 3 * padicValNat 2 j.val.factorial) (mem_univ last), add_assoc]
  apply Nat.add_le_add
  · exact sum_le_sum fun _ _ => Nat.add_le_add_right
      (DyadicBlock.iterate _ d (by decide : Odd (9 : ℤ)) hu) _
  · have h0 : blockDepth 1 9 U = 10 := first (d := 0) (by omega) hu he
    simp only [hlast, first hd hu he, h0]
    omega

theorem unique_minimum (hk : 0 < K) (hd : 0 < d) (ha : 3 * (d + 3) ≤ V)
    (hu : 1 < U) (he : depth (U - 1) = V) :
    prefixDepth K 9 U < prefixDepth K (perturbation d) U := by
  have := prefix_gap hk (d := d) (by omega) hu he
  omega

end

#print axioms universal_nine
#print axioms unique_minimum

end Max.Arithmetic.DyadicThreeSlope
