import Navier.Endpoint.JointGuard.BenchmarkReplay.Physical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Order.Fin.Basic

/-! Interior variation under mass-weighted adjoint transport on ordered meshes. -/

noncomputable section

namespace Navier.Endpoint.JointGuard.NonlinearReplay

open Finset

/-- Interior variation, counting only jumps between consecutive cells. -/
def cellVariation : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, x => ∑ i : Fin n, |x i.succ - x i.castSucc|

theorem cellVariation_succ {n : ℕ} (x : Fin (n+1) → ℝ) :
    cellVariation x = ∑ i : Fin n, |x i.succ - x i.castSucc| := rfl

theorem cellVariation_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ cellVariation x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact sum_nonneg fun _ _ => abs_nonneg _

/-- No two positive intersections of the old and new partitions cross in physical order. -/
def OrderedSupport {n m : ℕ} (R : Overlap (Fin n) (Fin m)) : Prop :=
  ∀ ⦃j k i l⦄, 0 < R.intersection j i → 0 < R.intersection k l → j < k → i ≤ l

/-- The reversed overlap averages new-cell densities with the old cell volumes. -/
def reverseOverlap {Old New : Type*} [Fintype Old] [Fintype New] (R : Overlap Old New) :
    Overlap New Old where
  oldMass := R.newMass
  newMass := R.oldMass
  intersection i j := R.intersection j i
  oldMass_pos := R.newMass_pos
  newMass_pos := R.oldMass_pos
  intersection_nonneg i j := R.intersection_nonneg j i
  row_mass := R.column_mass
  column_mass := R.row_mass

theorem reverseOverlap_remap {Old New : Type*} [Fintype Old] [Fintype New]
    (R : Overlap Old New) (y : New → ℝ) :
    (reverseOverlap R).remap y = R.densityPullback y := by
  funext i
  simp only [Overlap.densityPullback, Overlap.pullback, Overlap.remap, Overlap.weight,
    reverseOverlap, sum_div]
  apply sum_congr rfl
  intro j _
  field_simp [(R.oldMass_pos i).ne', (R.newMass_pos j).ne']

theorem OrderedSupport.reverse {m n : ℕ} {R : Overlap (Fin n) (Fin m)}
    (h : OrderedSupport R) : OrderedSupport (reverseOverlap R) := by
  intro i l j k hi hl hil
  by_contra! hkj
  exact (not_le_of_gt hil) (h hl hi hkj)

private theorem average_upper {I J : Type*} [Fintype I] [Fintype J] (R : Overlap I J)
    {x : I → ℝ} {b : ℝ} (h : ∀ i, x i ≤ b) (j : J) : R.remap x j ≤ b := by
  rw [← R.remap_const b j]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (R.weight_nonneg j i)

private theorem remap_monotone {n m : ℕ} {R : Overlap (Fin n) (Fin m)}
    (ordered : OrderedSupport R) {x : Fin n → ℝ} (hx : Monotone x) : Monotone (R.remap x) := by
  apply monotone_iff_forall_lt.2
  intro j k hjk
  have hbound (i : Fin n) (hi : 0 < R.intersection j i) : x i ≤ R.remap x k := by
    rw [← R.remap_const (x i) k]
    apply sum_le_sum
    intro l _
    by_cases hz : R.intersection k l = 0
    · simp [Overlap.weight, hz]
    · exact mul_le_mul_of_nonneg_left (hx (ordered hi ((R.intersection_nonneg k l).lt_of_ne'
        hz) hjk)) (R.weight_nonneg k l)
  calc
    R.remap x j ≤ R.remap (fun _ => R.remap x k) j := by
      apply sum_le_sum
      intro i _
      by_cases hz : R.intersection j i = 0
      · simp [Overlap.weight, hz]
      · exact mul_le_mul_of_nonneg_left (hbound i ((R.intersection_nonneg j i).lt_of_ne' hz))
          (R.weight_nonneg j i)
    _ = _ := R.remap_const _ _

private theorem jump_telescope {n : ℕ} (v : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (v i.succ - v i.castSucc)) = v (Fin.last n) - v 0 := by
  rw [sum_sub_distrib]
  linarith only [Fin.sum_univ_succ v, Fin.sum_univ_castSucc v]

private def jumpAt {n : ℕ} (x : Fin (n+1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then |x (⟨k,h⟩ : Fin n).succ - x (⟨k,h⟩ : Fin n).castSucc| else 0

private def accumulated {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ k ∈ range j.val, jumpAt x k

private theorem accumulated_succ {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) :
    accumulated x i.succ = accumulated x i.castSucc + |x i.succ - x i.castSucc| := by
  simp [accumulated, jumpAt, sum_range_succ, i.isLt]
  rfl

private theorem accumulated_bounds {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    0 ≤ accumulated x j ∧ accumulated x j ≤ cellVariation x := by
  have hn (k : ℕ) : 0 ≤ jumpAt x k := by dsimp [jumpAt]; split <;> positivity
  have hlast : (∑ k ∈ range n, jumpAt x k) = cellVariation x := by
    rw [← Fin.sum_univ_eq_sum_range (jumpAt x) n, cellVariation_succ]
    apply sum_congr rfl
    intro k _
    simp [jumpAt, k.isLt]
  exact ⟨sum_nonneg fun i _ => hn i, (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_of_lt_succ j.isLt)) (fun i _ _ => hn i)).trans_eq hlast⟩

/-- Ordered averaging is contractive on the interior jump seminorm for arbitrary
old and new cell counts, endpoints and unequal positive masses. -/
theorem remap_variation_le {n m : ℕ} (R : Overlap (Fin n) (Fin m))
    (ordered : OrderedSupport R) (x : Fin n → ℝ) :
    cellVariation (R.remap x) ≤ cellVariation x := by
  cases m with
  | zero => exact cellVariation_nonneg x
  | succ m =>
    cases n with
    | zero =>
      have h := R.row_mass (0 : Fin (m+1))
      simp at h
      exact ((R.newMass_pos 0).ne' h.symm).elim
    | succ n =>
      let V := accumulated x
      have hplus : Monotone (fun i => V i + x i) := Fin.monotone_iff_le_succ.2 fun i => by
        change accumulated x i.castSucc + x i.castSucc ≤ accumulated x i.succ + x i.succ
        rw [accumulated_succ]
        linarith only [neg_abs_le (x i.succ - x i.castSucc)]
      have hminus : Monotone (fun i => V i - x i) := Fin.monotone_iff_le_succ.2 fun i => by
        change accumulated x i.castSucc - x i.castSucc ≤ accumulated x i.succ - x i.succ
        rw [accumulated_succ]
        linarith only [le_abs_self (x i.succ - x i.castSucc)]
      have hjump (i : Fin m) :
          |R.remap x i.succ - R.remap x i.castSucc| ≤ R.remap V i.succ - R.remap V i.castSucc := by
        have hp := Fin.monotone_iff_le_succ.1 (remap_monotone ordered hplus) i
        have hm := Fin.monotone_iff_le_succ.1 (remap_monotone ordered hminus) i
        have hplus' (j : Fin (m+1)) :
            R.remap (fun k => V k + x k) j = R.remap V j + R.remap x j := by
          simp only [Overlap.remap, mul_add, sum_add_distrib]
        have hminus' (j : Fin (m+1)) :
            R.remap (fun k => V k - x k) j = R.remap V j - R.remap x j := by
          simp only [Overlap.remap, mul_sub, sum_sub_distrib]
        rw [hplus',hplus'] at hp
        rw [hminus',hminus'] at hm
        exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩
      rw [cellVariation_succ]
      calc
        _ ≤ ∑ i : Fin m, (R.remap V i.succ - R.remap V i.castSucc) := sum_le_sum fun i _ => hjump i
        _ = _ := jump_telescope _
        _ ≤ _ := by
          have hlo := R.remap_lower_bound (v := V) (fun j => (accumulated_bounds x j).1) 0
          have hhi := average_upper R (x := V) (fun j => (accumulated_bounds x j).2) (Fin.last m)
          linarith only [hlo,hhi]

/-- The actual mass-weighted density pullback is TV contractive. -/
theorem densityPullback_variation_le {n m : ℕ} (R : Overlap (Fin n) (Fin m))
    (ordered : OrderedSupport R) (x : Fin m → ℝ) :
    cellVariation (R.densityPullback x) ≤ cellVariation x := by
  rw [← reverseOverlap_remap]
  exact remap_variation_le _ ordered.reverse x

open DirectionalBenchmark.Replay

/-- Both registered remap directions have ordered support, including the two end cells. -/
theorem registered_orderedSupport (N : ℕ) (positive : 0 < N) (shifted : Bool) :
    OrderedSupport (registeredOverlap N positive shifted) := by
  intro j k i l hi hl hjk
  have hpos (s t : Fin N) (he : 0 < (registeredOverlap N positive shifted).intersection t s) :
      0 < overlapUnits (registeredCell N positive shifted s) (registeredCell N positive (!shifted) t) := by
    rw [registeredOverlap_intersection] at he
    by_contra! h
    have heq := Nat.eq_zero_of_le_zero h
    simp [heq] at he
  have hi' := registeredOverlap_support N positive shifted i j (hpos i j hi)
  have hl' := registeredOverlap_support N positive shifted l k (hpos l k hl)
  change j.val < k.val at hjk
  change i.val ≤ l.val
  cases shifted <;> simp only [Bool.false_eq_true, if_false, if_true] at hi' hl' <;> omega

theorem registered_densityPullback_variation_le (N : ℕ) (positive : 0 < N) (shifted : Bool)
    (x : Fin N → ℝ) :
    cellVariation ((registeredOverlap N positive shifted).densityPullback x) ≤ cellVariation x :=
  densityPullback_variation_le _ (registered_orderedSupport N positive shifted) x

private def crossedEntries (j i : Fin 3) : ℝ :=
  if j.val + i.val = 0 ∨ j.val + i.val = 3 then 5/18 else 1/36

/-- Equal old and new masses summing to one, with strictly positive intersections. -/
def crossedOverlap : Overlap (Fin 3) (Fin 3) where
  oldMass _ := 1/3
  newMass _ := 1/3
  intersection := crossedEntries
  oldMass_pos _ := by norm_num
  newMass_pos _ := by norm_num
  intersection_nonneg j i := by fin_cases j <;> fin_cases i <;> norm_num [crossedEntries]
  row_mass j := by
    fin_cases j <;> norm_num [Fin.sum_univ_three, crossedEntries]
    split_ifs <;> norm_num at *
    rename_i h
    revert h
    decide
  column_mass i := by
    fin_cases i <;> norm_num [Fin.sum_univ_three, crossedEntries]
    split_ifs <;> norm_num at *
    rename_i h
    revert h
    decide

/-- A strictly positive conservative crossed remap increases the TV of a single jump
from one to three halves, even though both masses and constants are preserved. -/
theorem crossed_increases_variation :
    (∀ j i, 0 < crossedOverlap.intersection j i) ∧ ¬ OrderedSupport crossedOverlap ∧
    let x : Fin 3 → ℝ := fun j => if j.val = 2 then 1 else 0
    cellVariation x = 1 ∧ cellVariation (crossedOverlap.densityPullback x) = 3/2 := by
  have hpos (j i : Fin 3) : 0 < crossedOverlap.intersection j i := by
    fin_cases j <;> fin_cases i <;> norm_num [crossedOverlap, crossedEntries]
  refine ⟨hpos, fun ho => ?_, ?_⟩
  · exact (by decide : ¬ (2:Fin 3) ≤ 0) (ho (hpos 0 2) (hpos 1 0) (by decide))
  · norm_num [cellVariation, Fin.sum_univ_two, Fin.sum_univ_three,
      Overlap.densityPullback, Overlap.pullback, Overlap.weight, crossedOverlap, crossedEntries]
    split_ifs <;> norm_num at *
    rename_i h
    revert h
    decide

/-- An ordered partition of the physical unit interval by its actual face coordinates. -/
structure FacePartition (n : ℕ) where
  face : Fin (n+1) → ℝ
  increasing : StrictMono face
  first : face 0 = 0
  last : face (Fin.last n) = 1

namespace FacePartition

variable {n m : ℕ}

def left (A : FacePartition n) (i : Fin n) : ℝ := A.face i.castSucc
def right (A : FacePartition n) (i : Fin n) : ℝ := A.face i.succ

theorem left_lt_right (A : FacePartition n) (i : Fin n) : A.left i < A.right i :=
  A.increasing Fin.castSucc_lt_succ

theorem right_le_left (A : FacePartition n) {i j : Fin n} (h : i < j) : A.right i ≤ A.left j :=
  A.increasing.monotone (show i.succ ≤ j.castSucc from h)

theorem left_nonneg (A : FacePartition n) (i : Fin n) : 0 ≤ A.left i := by
  rw [← A.first]
  exact A.increasing.monotone (Fin.zero_le _)

theorem right_le_one (A : FacePartition n) (i : Fin n) : A.right i ≤ 1 := by
  rw [← A.last]
  exact A.increasing.monotone (Fin.le_last _)

/-- Length of the intersection of the two physical cells. -/
def length (A : FacePartition n) (B : FacePartition m) (i : Fin n) (j : Fin m) : ℝ :=
  max 0 (min (A.right i) (B.right j) - max (A.left i) (B.left j))

private theorem clipped_difference {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = min d (max c b) - min d (max c a) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem sum_lengths (A : FacePartition n) (B : FacePartition m) (j : Fin m) :
    ∑ i, A.length B i j = B.right j - B.left j := by
  let f (k : Fin (n+1)) := min (B.right j) (max (B.left j) (A.face k))
  calc
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc) := by
      apply sum_congr rfl
      intro i _
      exact clipped_difference (a := A.left i) (b := A.right i)
        (c := B.left j) (d := B.right j) (A.left_lt_right i).le (B.left_lt_right j).le
    _ = f (Fin.last n) - f 0 := jump_telescope f
    _ = _ := by
      simp [f, A.first, A.last, max_eq_right ((B.left_lt_right j).le.trans (B.right_le_one j)),
        min_eq_left (B.right_le_one j), max_eq_left (B.left_nonneg j),
        min_eq_right (B.left_lt_right j).le]

/-- Conservative physical intersection averaging for arbitrary positive cell lengths
and independently chosen old and new counts. -/
def overlap (A : FacePartition n) (B : FacePartition m) : Overlap (Fin n) (Fin m) where
  oldMass i := A.right i - A.left i
  newMass j := B.right j - B.left j
  intersection j i := A.length B i j
  oldMass_pos i := sub_pos.mpr (A.left_lt_right i)
  newMass_pos j := sub_pos.mpr (B.left_lt_right j)
  intersection_nonneg _ _ := le_max_left _ _
  row_mass := sum_lengths A B
  column_mass i := by
    have he (j : Fin m) : A.length B i j = B.length A j i := by simp only [length, min_comm, max_comm]
    simpa only [he] using sum_lengths B A i

theorem overlap_ordered (A : FacePartition n) (B : FacePartition m) : OrderedSupport (A.overlap B) := by
  intro j k i l h₁ h₂ hjk
  change 0 < max 0 _ at h₁ h₂
  have h₁' := (lt_max_iff.mp h₁).resolve_left (lt_irrefl _)
  have h₂' := (lt_max_iff.mp h₂).resolve_left (lt_irrefl _)
  by_contra! hli
  have hadd : A.left i < B.right j :=
    (le_max_left _ _).trans_lt ((sub_pos.mp h₁').trans_le (min_le_right _ _))
  have hrev : B.left k < A.right l :=
    (le_max_right _ _).trans_lt ((sub_pos.mp h₂').trans_le (min_le_left _ _))
  exact (not_lt_of_ge (A.right_le_left hli)) (hadd.trans_le (B.right_le_left hjk) |>.trans hrev)

theorem densityPullback_variation (A : FacePartition n) (B : FacePartition m) (x : Fin m → ℝ) :
    cellVariation ((A.overlap B).densityPullback x) ≤ cellVariation x :=
  densityPullback_variation_le _ (A.overlap_ordered B) x

end FacePartition

/-- The actual normalized face grid used by the integer replay. -/
def registeredPartition (N : ℕ) (hp : 0 < N) (shifted : Bool) : FacePartition N where
  face i := (registeredFace N shifted i.val : ℝ) / (3*(N:ℝ))
  increasing := by
    intro i j hij
    have hN : 0 < (N:ℝ) := by exact_mod_cast hp
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (registeredFace_strictMono N shifted hij))
      (by positivity)
  first := by simp
  last := by
    have hN : 0 < (N:ℝ) := by exact_mod_cast hp
    simp [mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) hN.ne']

theorem registeredPartition_left (N : ℕ) (hp : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredPartition N hp shifted).left i = physicalCellLeft N hp shifted i := by
  simp [registeredPartition, FacePartition.left, physicalCellLeft,
    (registeredCell_endpoints N hp shifted i).1]

theorem registeredPartition_right (N : ℕ) (hp : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredPartition N hp shifted).right i = physicalCellRight N hp shifted i := by
  simp [registeredPartition, FacePartition.right, physicalCellRight,
    (registeredCell_endpoints N hp shifted i).2]

/-- The original integer registry's incoming mass agrees with the true face interval width. -/
theorem registered_oldMass_width (N : ℕ) (hp : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredOverlap N hp shifted).oldMass i =
      physicalCellRight N hp shifted i - physicalCellLeft N hp shifted i := by
  rw [registeredOverlap_oldMass]
  simp only [physicalCellRight, physicalCellLeft, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (registeredCell_left_lt_right N hp shifted i).le, sub_div]

private theorem cast_clipped_difference (a b : ℕ) :
    max (0:ℝ) ((a:ℝ) - b) = ((a-b:ℕ):ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have h' : a ≤ b := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h'))]

private theorem overlap_eq_of_intersections {n m : ℕ} {R S : Overlap (Fin n) (Fin m)}
    (h : ∀ j i, R.intersection j i = S.intersection j i) : R = S := by
  have hI : R.intersection = S.intersection := funext fun j => funext (h j)
  have ho : R.oldMass = S.oldMass := funext fun i => by rw [← R.column_mass i, ← S.column_mass i, hI]
  have hn : R.newMass = S.newMass := funext fun j => by rw [← R.row_mass j, ← S.row_mass j, hI]
  cases R
  cases S
  dsimp only at hI ho hn
  cases hI
  cases ho
  cases hn
  rfl

/-- The physical face construction specializes exactly to the executable overlap record. -/
theorem registeredPartition_overlap_eq (N : ℕ) (hp : 0 < N) (shifted : Bool) :
    (registeredPartition N hp shifted).overlap (registeredPartition N hp (!shifted)) =
      registeredOverlap N hp shifted := by
  apply overlap_eq_of_intersections
  intro j i
  change (registeredPartition N hp shifted).length (registeredPartition N hp (!shifted)) i j = _
  have hd : 0 ≤ 3*(N:ℝ) := by positivity
  simp only [FacePartition.length, registeredPartition_left, registeredPartition_right,
    physicalCellLeft, physicalCellRight, registeredOverlap_intersection, overlapUnits,
    Nat.cast_mul, Nat.cast_ofNat, min_div_div_right hd, max_div_div_right hd, ← sub_div]
  rw [← zero_div (3*(N:ℝ)), max_div_div_right hd, ← Nat.cast_min, ← Nat.cast_max,
    cast_clipped_difference]

/-- Every registered uniform or shifted partition admits the same estimate when
the old and new physical resolutions are allowed to differ. -/
theorem registered_cross_order_variation (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (oldShifted newShifted : Bool) (x : Fin M → ℝ) :
    cellVariation (((registeredPartition N hN oldShifted).overlap
      (registeredPartition M hM newShifted)).densityPullback x) ≤ cellVariation x :=
  FacePartition.densityPullback_variation ..

namespace FacePartition

open MeasureTheory

private theorem mean_points {n : ℕ} (A : FacePartition n) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ t : Fin n → ℝ, Monotone t ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      ∀ i, cellAverage f (A.left i) (A.right i) = f (t i) := by
  have mean (i : Fin n) : ∃ c ∈ Set.Icc (A.left i) (A.right i),
      cellAverage f (A.left i) (A.right i) = f c := by
    obtain ⟨c, hc, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
      (a := A.left i) (b := A.right i) (μ := volume) (g := fun _ => (1:ℝ))
      hf.continuousOn (continuous_const.intervalIntegrable _ _) (fun _ _ => zero_le_one)
    rw [Set.uIcc_of_le (A.left_lt_right i).le] at hc
    refine ⟨c, hc, (div_eq_iff (sub_ne_zero.mpr (A.left_lt_right i).ne')).2 ?_⟩
    simpa only [mul_one, intervalIntegral.integral_const, smul_eq_mul] using he
  choose t ht he using mean
  exact ⟨t, monotone_iff_forall_lt.2 (fun i j hij =>
    (ht i).2.trans ((A.right_le_left hij).trans (ht j).1)), fun i =>
    ⟨(A.left_nonneg i).trans (ht i).1, (ht i).2.trans (A.right_le_one i)⟩, he⟩

/-- A physical variation bound passes to the adjacent jumps of the true cell averages. -/
theorem average_variation_le {n : ℕ} (A : FacePartition n) {f v : ℝ → ℝ} (hf : Continuous f)
    (hjump : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ v y - v x) :
    cellVariation (fun i => cellAverage f (A.left i) (A.right i)) ≤ v 1 - v 0 := by
  obtain ⟨t, ht, hg, he⟩ := A.mean_points hf
  cases n with
  | zero => exact (abs_nonneg _).trans (hjump 0 1 le_rfl zero_le_one le_rfl)
  | succ n =>
    rw [cellVariation_succ]
    calc
      _ ≤ ∑ i : Fin n, (v (t i.succ) - v (t i.castSucc)) := by
        apply sum_le_sum
        intro i _
        rw [he,he]
        exact hjump _ _ (hg _).1 (ht Fin.castSucc_lt_succ.le) (hg _).2
      _ = v (t (Fin.last n)) - v (t 0) := jump_telescope (fun j => v (t j))
      _ ≤ _ := by
        have h₀ := (abs_nonneg _).trans (hjump 0 (t 0) le_rfl (hg _).1 (hg _).2)
        have h₁ := (abs_nonneg _).trans (hjump (t (Fin.last n)) 1 (hg _).1 (hg _).2 le_rfl)
        linarith only [h₀,h₁]

private def gapVariationPrimitive (x : ℝ) : ℝ := (3/8) * (x-1/2) * |x-1/2|

private theorem gap_jump (x y : ℝ) (hxy : x ≤ y) :
    |(-DirectionalBenchmark.chi y / 16) - (-DirectionalBenchmark.chi x / 16)| ≤
      gapVariationPrimitive y - gapVariationPrimitive x := by
  unfold gapVariationPrimitive DirectionalBenchmark.chi
  by_cases hy : y ≤ 1/2
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hy))]
    have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-x-y by linarith)
    exact abs_le.mpr ⟨by nlinarith only [h], by nlinarith only [h]⟩
  · have hy' : 0 ≤ y-1/2 := by linarith
    rw [abs_of_nonneg hy']
    by_cases hx : 1/2 ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y-1 by linarith)
      exact abs_le.mpr ⟨by nlinarith only [h], by nlinarith only [h]⟩
    · rw [abs_of_nonpos (by linarith : x-1/2 ≤ 0)]
      exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (x-1/2),sq_nonneg (y-1/2)],
        by nlinarith only [sq_nonneg (x-1/2),sq_nonneg (y-1/2)]⟩

theorem gap_average_variation {n : ℕ} (A : FacePartition n) :
    cellVariation (fun i => cellAverage (fun x => -DirectionalBenchmark.chi x / 16)
      (A.left i) (A.right i)) ≤ 3/16 := by
  have h := A.average_variation_le (f := fun x => -DirectionalBenchmark.chi x / 16)
    (v := gapVariationPrimitive) (by unfold DirectionalBenchmark.chi; fun_prop)
    (fun x y _ hxy _ => gap_jump x y hxy)
  norm_num [gapVariationPrimitive] at h
  exact h

theorem leading_average_variation {n : ℕ} (A : FacePartition n) :
    cellVariation (fun i => cellAverage (fun x => 1+x) (A.left i) (A.right i)) ≤ 1 := by
  have h := A.average_variation_le (f := fun x => 1+x) (v := id) (by fun_prop)
    (fun x y _ hxy _ => by simp only [add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr hxy),
      id_eq, le_refl])
  simpa using h

end FacePartition

/-- The registered gap weight density uses the replay's actual integrated row and physical mass. -/
theorem registered_gap_density_variation_le (N : ℕ) (hp : 0 < N) (shifted : Bool) :
    cellVariation (fun i => registeredGapWeight N hp shifted i /
      (registeredOverlap N hp shifted).oldMass i) ≤ 3/16 := by
  simpa only [registeredGapWeight_is_cell_integral, registered_oldMass_width, cellAverage,
    registeredPartition_left, registeredPartition_right] using
    (registeredPartition N hp shifted).gap_average_variation

/-- The leading guard uses the integral of its weight on each physical replay cell. -/
theorem registered_leading_density_variation_le (N : ℕ) (hp : 0 < N) (shifted : Bool) :
    cellVariation (fun i => (∫ x in physicalCellLeft N hp shifted i..physicalCellRight N hp shifted i,
      1+x) / (registeredOverlap N hp shifted).oldMass i) ≤ 1 := by
  simpa only [registered_oldMass_width, cellAverage, registeredPartition_left,
    registeredPartition_right] using (registeredPartition N hp shifted).leading_average_variation

end Navier.Endpoint.JointGuard.NonlinearReplay
