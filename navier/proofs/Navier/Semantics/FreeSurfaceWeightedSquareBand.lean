import Navier.Semantics.FreeSurfaceWeightedStateSpace
import Mathlib.Data.Int.Interval

/-! The canonical half-lattice square bands and an explicit rational s=2 tail. -/

namespace Navier.Semantics.FreeSurfaceWeightedSquareBand

open Set Filter FreeSurfaceModeFamily FreeSurfaceModeIndex
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def rightMode (a : ℕ) (b : ℤ) : Index :=
  ⟨![(a : ℤ) + 1, b], Or.inl (by simp)⟩

def rightEmbedding : ℕ × ℤ ↪ Index where
  toFun p := rightMode p.1 p.2
  inj' := by
    intro p q same
    have first := congrArg (fun i : Index => i.1 0) same
    have second := congrArg (fun i : Index => i.1 1) same
    simp only [rightMode, Matrix.cons_val_zero, Matrix.cons_val_one] at first second
    exact Prod.ext (by omega) second

def verticalEmbedding : ℕ ↪ Index where
  toFun := yAxis
  inj' := by
    intro a b same
    have second := congrArg (fun i : Index => i.1 1) same
    have second : (a : ℤ) + 1 = (b : ℤ) + 1 := by simpa [yAxis] using second
    omega

def rightBlock (R : ℕ) : Finset Index :=
  ((Finset.range R) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))).map rightEmbedding

def verticalBlock (R : ℕ) : Finset Index := (Finset.range R).map verticalEmbedding

def squareBand (R : ℕ) : Finset Index := rightBlock R ∪ verticalBlock R

def radius (i : Index) : ℕ := max (i.1 0).natAbs (i.1 1).natAbs

theorem right_vertical_disjoint (R S : ℕ) : Disjoint (rightBlock R) (verticalBlock S) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b, _, same⟩ := Finset.mem_map.mp hj
  have first := congrArg (fun i : Index => i.1 0) same
  simp [rightEmbedding, verticalEmbedding, rightMode, yAxis] at first
  omega

theorem squareBand_card (R : ℕ) : (squareBand R).card = 2 * R * (R + 1) := by
  have intervals : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  rw [squareBand, Finset.card_union_of_disjoint (right_vertical_disjoint R R)]
  simp only [rightBlock, verticalBlock, Finset.card_map, Finset.card_product,
    Finset.card_range, intervals]
  ring

theorem squareBand_zero : squareBand 0 = ∅ := by
  simp [squareBand, rightBlock, verticalBlock]

theorem mem_squareBand (R : ℕ) (i : Index) : i ∈ squareBand R ↔ radius i ≤ R := by
  constructor
  · intro inside
    rcases Finset.mem_union.mp inside with h | h
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.mp h
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab
      change max ((a : ℤ) + 1).natAbs b.natAbs ≤ R
      omega
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
      simp only [Finset.mem_range] at ha
      change max (0 : ℤ).natAbs ((a : ℤ) + 1).natAbs ≤ R
      omega
  · intro bound
    change max (i.1 0).natAbs (i.1 1).natAbs ≤ R at bound
    rcases i.2 with positive | ⟨zero, positive⟩
    · apply Finset.mem_union_left
      apply Finset.mem_map.mpr
      refine ⟨((i.1 0 - 1).toNat, i.1 1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        omega
      · apply Subtype.ext
        funext j
        fin_cases j <;> simp [rightEmbedding, rightMode]
        omega
    · apply Finset.mem_union_right
      apply Finset.mem_map.mpr
      refine ⟨(i.1 1 - 1).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · apply Subtype.ext
        funext j
        fin_cases j <;> simp [verticalEmbedding, yAxis, zero]
        omega

theorem squareBand_mono : Monotone squareBand := by
  intro R S order i inside
  exact (mem_squareBand S i).mpr (le_trans ((mem_squareBand R i).mp inside) order)

theorem squareBand_cofinal : Tendsto squareBand atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro s
  apply Filter.eventually_atTop.2
  refine ⟨s.sup radius, ?_⟩
  intro R large i inside
  exact (mem_squareBand R i).mpr (le_trans (Finset.le_sup inside) large)

theorem radius_pos (i : Index) : 0 < radius i := by
  have outside : i ∉ squareBand 0 := by rw [squareBand_zero]; simp
  rw [mem_squareBand] at outside
  omega

/-- shell n has square radius n+1, so there is no exceptional mean shell. -/
def shell (n : ℕ) : Finset Index := squareBand (n + 1) \ squareBand n

theorem mem_shell (n : ℕ) (i : Index) : i ∈ shell n ↔ radius i = n + 1 := by
  simp only [shell, Finset.mem_sdiff, mem_squareBand]
  omega

theorem shell_card (n : ℕ) : (shell n).card = 4 * (n + 1) := by
  have count := Finset.card_sdiff_add_card_eq_card (squareBand_mono (Nat.le_succ n))
  rw [squareBand_card, squareBand_card] at count
  change (shell n).card + 2 * n * (n + 1) = 2 * (n + 1) * (n + 1 + 1) at count
  nlinarith

theorem radius_sq_le (i : Index) : (radius i : ℝ) ^ 2 ≤ waveSquare (frequency i) := by
  have square (z : ℤ) : (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    have h : (z.natAbs : ℤ) ^ 2 = z ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) h
  unfold radius waveSquare frequency
  rcases le_total (i.1 0).natAbs (i.1 1).natAbs with h | h
  · rw [max_eq_right h, square]
    nlinarith [sq_nonneg (i.1 0 : ℝ)]
  · rw [max_eq_left h, square]
    nlinarith [sq_nonneg (i.1 1 : ℝ)]

def latticeWeight (i : Index) : ℝ := 1 / (1 + waveSquare (frequency i)) ^ 2

def reciprocal (n : ℕ) : ℝ := 2 / (1 + (n : ℝ) ^ 2)

def shellMajorant (n : ℕ) : ℝ := 4 * (n + 1 : ℝ) / (1 + (n + 1 : ℝ) ^ 2) ^ 2

theorem latticeWeight_nonnegative (i : Index) : 0 ≤ latticeWeight i := by
  unfold latticeWeight
  positivity

theorem shell_sum_le (n : ℕ) : ∑ i ∈ shell n, latticeWeight i ≤ shellMajorant n := by
  have each (i : Index) (inside : i ∈ shell n) : latticeWeight i ≤ 1 / (1 + (n + 1 : ℝ) ^ 2) ^ 2 := by
    have radius := radius_sq_le i
    rw [(mem_shell n i).mp inside] at radius
    push_cast at radius
    have squares : (1 + (n + 1 : ℝ) ^ 2) ^ 2 ≤ (1 + waveSquare (frequency i)) ^ 2 := by
      have positive := waveSquare_pos (frequency i)
      nlinarith
    exact one_div_le_one_div_of_le (by positivity) squares
  calc
    _ ≤ ∑ _i ∈ shell n, 1 / (1 + (n + 1 : ℝ) ^ 2) ^ 2 := Finset.sum_le_sum each
    _ = shellMajorant n := by simp [shell_card, shellMajorant]; ring

/-- A rational telescoper valid at n=0 too; no monotone-integral endpoint is needed. -/
theorem shellMajorant_le_telescope (n : ℕ) : shellMajorant n ≤ reciprocal n - reciprocal (n + 1) := by
  have identity : reciprocal n - reciprocal (n + 1) - shellMajorant n =
      2 * (n : ℝ) * (3 * (n : ℝ) + 4) /
        ((1 + (n : ℝ) ^ 2) * (1 + (n + 1 : ℝ) ^ 2) ^ 2) := by
    unfold reciprocal shellMajorant
    push_cast
    field_simp
    ring
  have nonnegative : 0 ≤ reciprocal n - reciprocal (n + 1) - shellMajorant n := by
    rw [identity]
    positivity
  linarith

theorem finite_shell_tail_le (R N : ℕ) : ∑ n ∈ Finset.Ico R N, shellMajorant n ≤ reciprocal R := by
  by_cases ordered : R ≤ N
  · calc
      _ ≤ ∑ n ∈ Finset.Ico R N, (reciprocal n - reciprocal (n + 1)) :=
        Finset.sum_le_sum (fun n _ => shellMajorant_le_telescope n)
      _ = reciprocal R - reciprocal N := by
        have h := Finset.sum_Ico_sub reciprocal ordered
        simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg h
      _ ≤ reciprocal R := sub_le_self _ (by unfold reciprocal; positivity)
  · have empty : Finset.Ico R N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [empty, Finset.sum_empty]
    unfold reciprocal
    positivity

theorem finite_lattice_tail_le (R : ℕ) (s : Finset Index)
    (outside : ∀ i ∈ s, i ∉ squareBand R) : ∑ i ∈ s, latticeWeight i ≤ reciprocal R := by
  classical
  have above (i : Index) (inside : i ∈ s) : R < radius i := by
    have h := outside i inside
    rw [mem_squareBand] at h
    omega
  have maps (i : Index) (inside : i ∈ s) : radius i - 1 ∈ Finset.Ico R (s.sup radius) := by
    have lower := above i inside
    have upper := Finset.le_sup (f := radius) inside
    simp only [Finset.mem_Ico]
    omega
  calc
    _ = ∑ n ∈ Finset.Ico R (s.sup radius), ∑ i ∈ s with radius i - 1 = n, latticeWeight i :=
      (Finset.sum_fiberwise_of_maps_to maps latticeWeight).symm
    _ ≤ ∑ n ∈ Finset.Ico R (s.sup radius), ∑ i ∈ shell n, latticeWeight i := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i inside
        have parts := Finset.mem_filter.mp inside
        have positive := radius_pos i
        exact (mem_shell n i).mpr (by omega)
      · intro i _ _
        exact latticeWeight_nonnegative i
    _ ≤ ∑ n ∈ Finset.Ico R (s.sup radius), shellMajorant n :=
      Finset.sum_le_sum (fun n _ => shell_sum_le n)
    _ ≤ reciprocal R := finite_shell_tail_le R (s.sup radius)

theorem latticeWeight_summable : Summable latticeWeight := by
  apply summable_of_sum_le latticeWeight_nonnegative
  intro s
  exact finite_lattice_tail_le 0 s (fun i _ => by rw [squareBand_zero]; simp)

theorem lattice_tail_summable (R : ℕ) : Summable (fun i : {i : Index // i ∉ squareBand R} => latticeWeight i.1) :=
  latticeWeight_summable.subtype _

theorem lattice_tail_le (R : ℕ) :
    (∑' i : {i : Index // i ∉ squareBand R}, latticeWeight i.1) ≤ 2 / (1 + (R : ℝ) ^ 2) := by
  classical
  apply Real.tsum_le_of_sum_le
    (f := fun i : {i : Index // i ∉ squareBand R} => latticeWeight i.1)
    (fun i => latticeWeight_nonnegative i.1)
  intro s
  let embedding : {i : Index // i ∉ squareBand R} ↪ Index := ⟨Subtype.val, Subtype.val_injective⟩
  have h := finite_lattice_tail_le R (s.map embedding) (by
    intro i inside
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp inside
    exact j.2)
  simpa only [Finset.sum_map, embedding, reciprocal, Function.Embedding.coeFn_mk] using h

end
end Navier.Semantics.FreeSurfaceWeightedSquareBand
