import Mhd.Hall.HallGuideCurrentBound

/-!
# A finite-period gap for native exact fields

Averaging the three commuting wraps annihilates exact curls. Telescoping along
each wrap gives a geometric bound with no Fourier-mode enumeration.
-/

namespace Mhd.HallGuidePeriodGap

open HallGuideCovariance (CommutesWithWraps curl_translate nativeSize_add_le nativeSize_translate)
open HallGuideCovariance (exactSector)
open HallGuideCurrentBound (axisDifference sum_forwardDifference_sq_eq_currentSize_sq)
open HallMidpoint (nativeSize_nonneg nativeSize_smul)
open HallSpectralTail (currentSize)
open HallTerminalObservation (nativeSize)
open NativeHallGuide (Density Grid curl)

open scoped BigOperators

noncomputable section

variable {Site : Type*}

private def pull (s : Equiv.Perm Site) : Module.End ℝ (Density Site) where
  toFun u := u ∘ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pull_mul (s t : Equiv.Perm Site) (u : Density Site) :
    pull s (pull t u) = pull (t * s) u := rfl

private theorem size_pull [Fintype Site] (grid : Grid Site) (s : Equiv.Perm Site) (u : Density Site) :
    nativeSize grid (pull s u) = nativeSize grid u := nativeSize_translate grid s u

private theorem size_sum_le [Fintype Site] (grid : Grid Site) {ι : Type*} (s : Finset ι)
    (u : ι → Density Site) : nativeSize grid (∑ i ∈ s, u i) ≤ ∑ i ∈ s, nativeSize grid (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (nativeSize_add_le grid _ _).trans (add_le_add le_rfl ih)

private def average (s : Equiv.Perm Site) (n : ℕ) : Module.End ℝ (Density Site) :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, pull (s ^ j)

private theorem average_apply (s : Equiv.Perm Site) (n : ℕ) (u : Density Site) :
    average s n u = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, pull (s ^ j) u := by
  simp [average, LinearMap.sum_apply]

private theorem size_average_le [Fintype Site] (grid : Grid Site) (s : Equiv.Perm Site) {n : ℕ} (hn : 0 < n)
    (u : Density Site) : nativeSize grid (average s n u) ≤ nativeSize grid u := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [average_apply, nativeSize_smul, abs_of_nonneg (inv_nonneg.mpr hn'.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, nativeSize grid (pull (s ^ j) u) := by
      exact mul_le_mul_of_nonneg_left (size_sum_le grid _ _) (inv_nonneg.mpr hn'.le)
    _ = _ := by simp [size_pull, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn'.ne']

private theorem next_sub (s : Equiv.Perm Site) (n : ℕ) (u : Density Site) :
    pull (s ^ (n + 1)) u - pull (s ^ n) u = pull (s ^ n) (pull s u - u) := by
  rw [map_sub, pull_mul, pow_succ']

private theorem size_pull_pow_sub_le [Fintype Site] (grid : Grid Site) (s : Equiv.Perm Site)
    (u : Density Site) (n : ℕ) :
    nativeSize grid (pull (s ^ n) u - u) ≤ (n : ℝ) * nativeSize grid (pull s u - u) := by
  induction n with
  | zero => simp [pull]
  | succ n ih =>
    have hsplit : pull (s ^ (n + 1)) u - u =
        (pull (s ^ (n + 1)) u - pull (s ^ n) u) + (pull (s ^ n) u - u) := by abel
    rw [hsplit, next_sub]
    calc
      _ ≤ nativeSize grid (pull (s ^ n) (pull s u - u)) + nativeSize grid (pull (s ^ n) u - u) :=
        nativeSize_add_le grid _ _
      _ ≤ ((n : ℝ) + 1) * nativeSize grid (pull s u - u) := by
        rw [size_pull, add_mul, one_mul, add_comm ((n : ℝ) * _)]
        exact add_le_add le_rfl ih
      _ = _ := by norm_cast

private theorem size_sub_comm [Fintype Site] (grid : Grid Site) (u v : Density Site) :
    nativeSize grid (u - v) = nativeSize grid (v - u) := by
  rw [show u - v = (-1 : ℝ) • (v - u) by simp, nativeSize_smul, abs_neg, abs_one, one_mul]

private theorem size_sub_average_le [Fintype Site] (grid : Grid Site) (s : Equiv.Perm Site) {n : ℕ}
    (hn : 0 < n) (u : Density Site) :
    nativeSize grid (u - average s n u) ≤ (n : ℝ) * nativeSize grid (pull s u - u) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have havg : average s n u - u = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (pull (s ^ j) u - u) := by
    rw [average_apply, Finset.sum_sub_distrib, smul_sub]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn'.ne', one_smul]
  rw [size_sub_comm, havg, nativeSize_smul, abs_of_nonneg (inv_nonneg.mpr hn'.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, nativeSize grid (pull (s ^ j) u - u) := by
      exact mul_le_mul_of_nonneg_left (size_sum_le grid _ _) (inv_nonneg.mpr hn'.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, (n : ℝ) * nativeSize grid (pull s u - u) := by
      gcongr with j hj
      exact (size_pull_pow_sub_le grid s u j).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le)
          (nativeSize_nonneg grid _))
    _ = _ := by simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn'.ne']

private theorem pull_average_of_commute {s t : Equiv.Perm Site} (hst : Commute s t) (n : ℕ)
    (u : Density Site) : pull t (average s n u) = average s n (pull t u) := by
  simp only [average_apply, map_smul, map_sum, pull_mul]
  simp only [(hst.pow_left _).eq]

private theorem pull_average_self (s : Equiv.Perm Site) {n : ℕ} (hs : s ^ n = 1)
    (u : Density Site) : pull s (average s n u) = average s n u := by
  have htel (j : ℕ) : (∑ k ∈ Finset.range j, (pull (s ^ (k + 1)) u - pull (s ^ k) u)) =
      pull (s ^ j) u - u := by
    induction j with
    | zero => simp [pull]
    | succ j ih => rw [Finset.sum_range_succ, ih]; abel
  have hsum := htel n
  rw [hs, show pull 1 u = u from rfl, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at hsum
  simp only [average_apply, map_smul, map_sum, pull_mul, ← pow_succ, hsum]

private theorem curl_average (grid : Grid Site) {s : Equiv.Perm Site}
    (hs : CommutesWithWraps grid s) (n : ℕ) (u : Density Site) :
    curl grid (average s n u) = average s n (curl grid u) := by
  simp only [average_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact curl_translate ⟨hs.x.pow_left j, hs.y.pow_left j, hs.z.pow_left j⟩ u

private theorem curl_eq_zero_of_fixed (grid : Grid Site) (u : Density Site)
    (hx : pull grid.wraps.x u = u) (hy : pull grid.wraps.y u = u) (hz : pull grid.wraps.z u = u) :
    curl grid u = 0 := by
  have hpoint (s : Equiv.Perm Site) (hs : pull s u = u) (q : Site) : u (s q) = u q :=
    congrFun hs q
  funext q
  simp [curl, HallAdjoint.Periodic.Field.ofComponents, HallAdjoint.Periodic.Field.x,
    HallAdjoint.Periodic.Field.y, HallAdjoint.Periodic.Field.z,
    hpoint _ hx, hpoint _ hy, hpoint _ hz]

/-- Positive periods of the actual wrap permutations. Each period may be a multiple of
the shortest period. This also covers singleton axes and disconnected wrap orbits. -/
structure WrapPeriods (grid : Grid Site) where
  x : ℕ
  y : ℕ
  z : ℕ
  x_pos : 0 < x
  y_pos : 0 < y
  z_pos : 0 < z
  x_wrap : grid.wraps.x ^ x = 1
  y_wrap : grid.wraps.y ^ y = 1
  z_wrap : grid.wraps.z ^ z = 1

/-- The sum of the three physical period lengths. -/
def WrapPeriods.length {grid : Grid Site} (p : WrapPeriods grid) : ℝ :=
  p.x * grid.spacing.1 + p.y * grid.spacing.2.1 + p.z * grid.spacing.2.2

theorem WrapPeriods.length_pos {grid : Grid Site} (p : WrapPeriods grid) : 0 < p.length := by
  have hx : 0 < (p.x : ℝ) := by exact_mod_cast p.x_pos
  have hy : 0 < (p.y : ℝ) := by exact_mod_cast p.y_pos
  have hz : 0 < (p.z : ℝ) := by exact_mod_cast p.z_pos
  obtain ⟨h₁, h₂, h₃⟩ := grid.spacing_pos
  dsimp [WrapPeriods.length]
  positivity

private theorem average_curl_eq_zero (grid : Grid Site) (p : WrapPeriods grid)
    (u : Density Site) :
    average grid.wraps.x p.x (average grid.wraps.y p.y (average grid.wraps.z p.z (curl grid u))) = 0 := by
  rw [← curl_average grid (CommutesWithWraps.wrapZ grid),
    ← curl_average grid (CommutesWithWraps.wrapY grid),
    ← curl_average grid (CommutesWithWraps.wrapX grid)]
  apply curl_eq_zero_of_fixed grid
  · exact pull_average_self grid.wraps.x p.x_wrap _
  · rw [pull_average_of_commute grid.wraps.xy, pull_average_self _ p.y_wrap]
  · rw [pull_average_of_commute grid.wraps.xz, pull_average_of_commute grid.wraps.yz,
      pull_average_self _ p.z_wrap]

private theorem nativeSize_le_wrapDifferences [Fintype Site] (grid : Grid Site) (p : WrapPeriods grid)
    (v : exactSector grid) :
    nativeSize grid v ≤
      p.x * grid.spacing.1 * nativeSize grid (grid.spacing.1⁻¹ • (v.val ∘ grid.wraps.x - v.val)) +
      p.y * grid.spacing.2.1 * nativeSize grid (grid.spacing.2.1⁻¹ • (v.val ∘ grid.wraps.y - v.val)) +
      p.z * grid.spacing.2.2 * nativeSize grid (grid.spacing.2.2⁻¹ • (v.val ∘ grid.wraps.z - v.val)) := by
  let ax := average grid.wraps.x p.x
  let ay := average grid.wraps.y p.y
  let az := average grid.wraps.z p.z
  let u := v.val
  have hzero : ax (ay (az u)) = 0 := by
    obtain ⟨w, hw⟩ := v.property
    change curl grid w = u at hw
    rw [← hw]
    exact average_curl_eq_zero grid p w
  have hsplit : u = (u - ax u) + ax (u - ay u) + ax (ay (u - az u)) := by
    simp only [map_sub, hzero]
    abel
  have hbound : nativeSize grid u ≤
      p.x * nativeSize grid (pull grid.wraps.x u - u) +
      p.y * nativeSize grid (pull grid.wraps.y u - u) +
      p.z * nativeSize grid (pull grid.wraps.z u - u) := by
    calc
      _ = nativeSize grid ((u - ax u) + ax (u - ay u) + ax (ay (u - az u))) := congrArg _ hsplit
      _ ≤ nativeSize grid (u - ax u) + nativeSize grid (ax (u - ay u)) +
          nativeSize grid (ax (ay (u - az u))) :=
        (nativeSize_add_le grid _ _).trans (add_le_add (nativeSize_add_le grid _ _) le_rfl)
      _ ≤ _ := by
        gcongr
        · exact size_sub_average_le grid _ p.x_pos u
        · exact (size_average_le grid _ p.x_pos _).trans (size_sub_average_le grid _ p.y_pos u)
        · exact (size_average_le grid _ p.x_pos _).trans ((size_average_le grid _ p.y_pos _).trans
            (size_sub_average_le grid _ p.z_pos u))
  have hscale (δ : ℝ) (hd : 0 < δ) (f : Density Site) (n : ℕ) :
      n * δ * nativeSize grid (δ⁻¹ • f) = n * nativeSize grid f := by
    rw [nativeSize_smul, abs_of_nonneg (inv_nonneg.mpr hd.le), ← mul_assoc,
      mul_assoc (n : ℝ) δ, mul_inv_cancel₀ hd.ne', mul_one]
  rw [hscale _ grid.spacing_pos.1, hscale _ grid.spacing_pos.2.1, hscale _ grid.spacing_pos.2.2]
  exact hbound

/-- The reciprocal of the sum of the period lengths is a lower current gap
on the exact curl sector. Any larger certified gap can sharpen the derivative cap. -/
theorem WrapPeriods.current_gap [Fintype Site] {grid : Grid Site} (p : WrapPeriods grid)
    (v : exactSector grid) : p.length⁻¹ * nativeSize grid v ≤ currentSize grid v := by
  have haxis (i : Fin 3) : nativeSize grid (axisDifference grid i v) ≤ currentSize grid v := by
    apply le_of_sq_le_sq _ (nativeSize_nonneg grid _)
    rw [← sum_forwardDifference_sq_eq_currentSize_sq grid v]
    exact Finset.single_le_sum (f := fun j ↦ nativeSize grid (axisDifference grid j v) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hx : nativeSize grid (grid.spacing.1⁻¹ • (v.val ∘ grid.wraps.x - v.val)) ≤ currentSize grid v :=
    haxis 0
  have hy : nativeSize grid (grid.spacing.2.1⁻¹ • (v.val ∘ grid.wraps.y - v.val)) ≤ currentSize grid v :=
    haxis 1
  have hz : nativeSize grid (grid.spacing.2.2⁻¹ • (v.val ∘ grid.wraps.z - v.val)) ≤ currentSize grid v :=
    haxis 2
  have h := nativeSize_le_wrapDifferences grid p v
  have hb : nativeSize grid v ≤ p.length * currentSize grid v := by
    obtain ⟨h₁, h₂, h₃⟩ := grid.spacing_pos
    calc
      _ ≤ _ := h
      _ ≤ p.x * grid.spacing.1 * currentSize grid v + p.y * grid.spacing.2.1 * currentSize grid v +
          p.z * grid.spacing.2.2 * currentSize grid v := by gcongr
      _ = _ := by simp only [WrapPeriods.length, add_mul]
  calc
    _ ≤ p.length⁻¹ * (p.length * currentSize grid v) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr p.length_pos.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ p.length_pos.ne', one_mul]

end

/-- info: 'Mhd.HallGuidePeriodGap.WrapPeriods.current_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WrapPeriods.current_gap

end Mhd.HallGuidePeriodGap
