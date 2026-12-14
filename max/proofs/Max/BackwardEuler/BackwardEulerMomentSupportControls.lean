import Max.BackwardEuler.BackwardEulerMomentRadius
import Max.BackwardEuler.BackwardEulerDeadlineCutoff
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Exact controls for sparse Euler moment support -/

namespace Max.LossRelative

open Filter Set Metric
open scoped BigOperators Matrix Topology

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

/-- The degree pair for the four-node pool. -/
def quadraticSupportDegree : Fin 2 → ℕ := ![1, 2]

/-- The supplied pool uses the entire allowed interval `[0,1]`. -/
def quadraticSupportPool : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]

/-- The original moment coordinates on the quadratic curve. -/
def quadraticSupportColumn (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, x ^ 2]

private theorem quadratic_support_target :
    eulerPowerMomentVector 1 quadraticSupportDegree = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 3] := by
  ext i
  fin_cases i <;> norm_num [eulerPowerMomentVector, eulerPowerMoment, quadraticSupportDegree]

/-- A smaller law from the original pool already satisfies the improved cutoff. -/
theorem quadratic_support_cutoff_law :
    let node : Fin 2 → ℝ := ![1 / 3, 1]
    let weight : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    TransformedCutoffLaw 1 1 2 (1 / 3) node weight ∧
      (∀ j, 0 < weight j) ∧ Function.Injective node ∧
      Set.range node ⊆ Set.range quadraticSupportPool := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [mem_Ioc]
  · norm_num [eulerPowerMoment, Fin.sum_univ_two]
  · norm_num [eulerPowerMoment, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num
  · intro i j eq
    fin_cases i <;> fin_cases j <;> norm_num at eq <;> rfl
  · rintro x ⟨j, rfl⟩
    fin_cases j
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

/-- The Euler target satisfies the cutoff promise at `1/3`. -/
theorem quadratic_support_cutoff_promise :
    eulerPowerMomentVector 1 quadraticSupportDegree ∈
      eulerPowerMomentHull (1 / 3) quadraticSupportDegree := by
  have law := quadratic_support_cutoff_law.1
  refine eulerPowerMomentVector_mem_hull_of_power_moments quadraticSupportDegree
    ![1 / 3, 1] ![3 / 4, 1 / 4] ?_ law.nonneg law.mass ?_
  · intro j
    exact ⟨by simpa only [pow_one] using (law.support j).2, (law.support j).1.2⟩
  · intro i
    fin_cases i
    · exact law.moment_k
    · exact law.moment_n

/-- The nominal pilot radius `E / (4m)` at slack `1/3`. -/
def quadraticSupportPilotRadius : ℝ := 1 / (1024 * (48 : ℝ) ^ 4)

theorem quadratic_support_pilot_radius_eq :
    let h := min (min (1 / 3 : ℝ) 1) (2 : ℝ)⁻¹ / (2 * 2)
    quadraticSupportPilotRadius = ((h / 4) ^ (4 : ℕ) / (8 * 1 * 2 ^ 3 * 2)) / (4 * 2) := by
  norm_num [quadraticSupportPilotRadius, min_def]

/-- Node indices for the three supplied pilots. -/
def quadraticSupportPilotIndex (p : Fin 3) : Fin 3 → Fin 4 :=
  (![![0, 1, 2], ![0, 1, 2], ![0, 2, 3]] : Fin 3 → Fin 3 → Fin 4) p

/-- Each pilot uses three strictly positive rational masses. -/
def quadraticSupportPilotWeight (p : Fin 3) : Fin 3 → ℝ :=
  let r := quadraticSupportPilotRadius
  (![![1 / 4, 3 * r, 3 / 4 - 3 * r],
      ![1 / 4 - 9 * r / 2, 6 * r, 3 / 4 - 3 * r / 2],
      ![1 / 4 + 3 * r / 2, 3 / 4 - 9 * r / 2, 3 * r]] : Fin 3 → Fin 3 → ℝ) p

/-- The nominal pilot directions are `-1`, `e₁`, and `e₂`. -/
private def quadraticSupportPilotDirection (p : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((![![-1, -1], ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) p)

def quadraticSupportPilotTarget (p : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  eulerPowerMomentVector 1 quadraticSupportDegree + quadraticSupportPilotRadius • quadraticSupportPilotDirection p

/-- All of the submitted nodes lie in the original window, and every pool
node occurs in a furnished pilot. -/
theorem quadratic_support_pilot_union :
    (∀ k, quadraticSupportPool k ∈ Icc 0 1) ∧
      ∀ k, ∃ p j, quadraticSupportPilotIndex p j = k := by
  constructor
  · intro k
    fin_cases k <;> norm_num [quadraticSupportPool, mem_Icc]
  · intro k
    fin_cases k
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨2, 2, rfl⟩

/-- The four-node pool and each submitted index list are strictly ordered. -/
theorem quadratic_support_pool_order :
    StrictMono quadraticSupportPool ∧ ∀ p, StrictMono (quadraticSupportPilotIndex p) := by
  constructor
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    fin_cases k
    · change (0 : ℝ) < 1 / 3
      norm_num
    · change (1 / 3 : ℝ) < 2 / 3
      norm_num
    · change (2 / 3 : ℝ) < 1
      norm_num
  · intro p
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    fin_cases p <;> fin_cases k <;> decide

/-- The three furnished pilots hit the prescribed nominal vertices exactly. -/
theorem quadratic_support_exact_pilots (p : Fin 3) :
    (∀ j, 0 < quadraticSupportPilotWeight p j) ∧
      (∑ j, quadraticSupportPilotWeight p j) = 1 ∧
      (∑ j, quadraticSupportPilotWeight p j •
        quadraticSupportColumn (quadraticSupportPool (quadraticSupportPilotIndex p j))) =
          quadraticSupportPilotTarget p := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases p <;> fin_cases j <;>
      norm_num [quadraticSupportPilotWeight, quadraticSupportPilotRadius]
  · fin_cases p <;>
      norm_num [quadraticSupportPilotWeight, quadraticSupportPilotRadius, Fin.sum_univ_three]
  · ext i
    fin_cases p <;> fin_cases i <;>
      norm_num [quadraticSupportPilotWeight, quadraticSupportPilotRadius, quadraticSupportPilotIndex,
        quadraticSupportPool, quadraticSupportColumn, quadraticSupportPilotTarget,
        quadraticSupportPilotDirection, quadratic_support_target, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]

/-- Equal outer weights return the Euler target. -/
theorem quadratic_support_pilot_average :
    (∑ p, (1 / 3 : ℝ) • quadraticSupportPilotTarget p) =
      eulerPowerMomentVector 1 quadraticSupportDegree := by
  ext i
  fin_cases i <;>
    norm_num [quadraticSupportPilotTarget, quadraticSupportPilotRadius, quadraticSupportPilotDirection, quadratic_support_target,
      Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]

/-- A closed ball of radius `1/36` lies in the hull of the original four columns. -/
theorem quadratic_support_pool_ball :
    closedBall (eulerPowerMomentVector 1 quadraticSupportDegree) (1 / 36) ⊆
      convexHull ℝ (Set.range fun k => quadraticSupportColumn (quadraticSupportPool k)) := by
  rw [quadratic_support_target]
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  let t := y 0 - 1 / 2
  let z := y 1 - 1 / 3
  have coord (i : Fin 2) :
      |(y - WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 3]) i| ≤ 1 / 36 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans hy
  have ht : |t| ≤ 1 / 36 := by simpa [t, PiLp.sub_apply] using coord 0
  have hz : |z| ≤ 1 / 36 := by simpa [z, PiLp.sub_apply] using coord 1
  have t_bounds := abs_le.mp ht
  have z_bounds := abs_le.mp hz
  let e := 1 / 8 + (9 / 4) * (z - t)
  let s := 3 / 8 - (9 / 4) * (z - t)
  let w : Fin 4 → ℝ := ![e, s - 3 * t, s + 3 * t, e]
  refine mem_convexHull_of_exists_fintype w (fun k => quadraticSupportColumn (quadraticSupportPool k))
    ?_ ?_ (fun k => ⟨k, rfl⟩) ?_
  · intro k
    fin_cases k <;> dsimp [w, e, s] <;>
      linarith only [t_bounds.1, t_bounds.2, z_bounds.1, z_bounds.2]
  · norm_num [Fin.sum_univ_four, w, e, s]
    ring
  · ext i
    fin_cases i <;>
      norm_num [quadraticSupportColumn, quadraticSupportPool, w, e, s, t, z,
        Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply] <;> ring

private theorem quadratic_support_pair_masses (w : Fin 4 → ℝ)
    (mass : ∑ k, w k = 1)
    (first : ∑ k, w k * quadraticSupportPool k = 1 / 2)
    (second : ∑ k, w k * quadraticSupportPool k ^ 2 = 1 / 3) :
    w 2 = 3 * w 0 ∧ w 1 = 3 * w 3 := by
  norm_num [Fin.sum_univ_four, quadraticSupportPool] at mass first second
  constructor <;> linarith only [mass, first, second]

/-- Every three distinct submitted nodes miss one member of a pair and must
also give the other member zero mass. -/
theorem quadratic_support_no_positive_triple {node weight : Fin 3 → ℝ}
    (distinct : Function.Injective node) (support : Set.range node ⊆ Set.range quadraticSupportPool)
    (positive : ∀ j, 0 < weight j) (mass : ∑ j, weight j = 1)
    (moments : ∀ i, ∑ j, weight j * node j ^ quadraticSupportDegree i =
      eulerPowerMoment 1 (quadraticSupportDegree i)) : False := by
  have belongs (j : Fin 3) : node j ∈ Set.range quadraticSupportPool := support ⟨j, rfl⟩
  choose index index_eq using belongs
  have injective : Function.Injective index := fun i j eq =>
    distinct ((index_eq i).symm.trans (eq ▸ index_eq j))
  let w (i : Fin 4) := ∑ j, if index j = i then weight j else 0
  have evaluate (f : Fin 4 → ℝ) : ∑ i, w i * f i = ∑ j, weight j * f (index j) := by
    simp only [w, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have pooledMass : ∑ i, w i = 1 := by simpa only [mul_one, mass] using evaluate (fun _ => 1)
  have pooledFirst : ∑ i, w i * quadraticSupportPool i = 1 / 2 := by
    rw [evaluate]
    simpa only [index_eq, quadraticSupportDegree, Matrix.cons_val_zero, pow_one,
      show eulerPowerMoment 1 1 = 1 / 2 by norm_num [eulerPowerMoment]] using moments 0
  have pooledSecond : ∑ i, w i * quadraticSupportPool i ^ 2 = 1 / 3 := by
    rw [evaluate]
    have h := moments 1
    change ∑ j, weight j * node j ^ 2 = eulerPowerMoment 1 2 at h
    simpa only [index_eq, show eulerPowerMoment 1 2 = 1 / 3 by norm_num [eulerPowerMoment]] using h
  obtain ⟨pair02, pair13⟩ := quadratic_support_pair_masses w pooledMass pooledFirst pooledSecond
  let s := Finset.univ.image index
  have card : s.card = 3 := by simp [s, Finset.card_image_of_injective _ injective]
  have zero_iff (i : Fin 4) : w i = 0 ↔ i ∉ s := by
    constructor
    · intro zero mem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp mem
      have bound := Finset.single_le_sum (f := fun k => if index k = i then weight k else 0)
        (fun k _ => ite_nonneg (positive k).le le_rfl) (Finset.mem_univ j)
      rw [if_pos hj] at bound
      exact (positive j).not_ge (zero ▸ bound)
    · intro missing
      refine Finset.sum_eq_zero fun j _ => if_neg (fun eq => ?_)
      exact missing (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, eq⟩)
  have mem02 : (2 : Fin 4) ∈ s ↔ (0 : Fin 4) ∈ s := by
    rw [← not_iff_not, ← zero_iff, ← zero_iff, pair02, mul_eq_zero]
    norm_num
  have mem13 : (3 : Fin 4) ∈ s ↔ (1 : Fin 4) ∈ s := by
    rw [← not_iff_not, ← zero_iff, ← zero_iff, pair13, mul_eq_zero]
    norm_num
  have count : (∑ i : Fin 4, if i ∈ s then 1 else 0) = (3 : ℕ) := by
    simp [Finset.sum_ite_mem, card]
  rw [Fin.sum_univ_four] at count
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    simp [h0, h1, mem02, mem13] at count

/-- An equal mixture of the two middle columns serves as a third anchor.
Expansion gives four positive original node masses. -/
theorem quadratic_support_mixed_anchor :
    let v := fun j => quadraticSupportColumn (quadraticSupportPool j)
    let w : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
    (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      (1 / 8 : ℝ) • v 0 + (1 / 8 : ℝ) • v 3 + (3 / 4 : ℝ) • ((1 / 2 : ℝ) • (v 1 + v 2)) =
        (∑ j, w j • v j) ∧
      (∑ j, w j • v j) = eulerPowerMomentVector 1 quadraticSupportDegree := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_four]
  · ext i
    fin_cases i <;> norm_num [quadraticSupportColumn, quadraticSupportPool, Fin.sum_univ_four,
      PiLp.add_apply, PiLp.smul_apply]
  · ext i
    fin_cases i <;> norm_num [quadraticSupportColumn, quadraticSupportPool, Fin.sum_univ_four,
      PiLp.smul_apply, quadratic_support_target]

namespace QuadraticSupportRatioTie

/-- A second quadratic pool with a tied pair in its elimination circuit. -/
def node : Fin 4 → ℝ := ![0, 1 / 4, 2 / 3, 5 / 6]

def pilotRadius : ℝ := (1 / 2 : ℝ) ^ 34

def pilotIndex (p : Fin 3) : Fin 3 → Fin 4 :=
  (![![0, 1, 2], ![0, 1, 2], ![0, 1, 3]] : Fin 3 → Fin 3 → Fin 4) p

def pilotWeight (p : Fin 3) : Fin 3 → ℝ :=
  let r := pilotRadius
  (![![1 / 4 - r / 2, 16 * r / 5, 3 / 4 - 27 * r / 10],
      ![1 / 4 - 11 * r / 2, 32 * r / 5, 3 / 4 - 9 * r / 10],
      ![24 * r / 5, 4 / 7 - 48 * r / 7, 3 / 7 + 72 * r / 35]] : Fin 3 → Fin 3 → ℝ) p

private def expandedPilot (p : Fin 3) : Fin 4 → ℝ :=
  (![![pilotWeight 0 0, pilotWeight 0 1, pilotWeight 0 2, 0],
      ![pilotWeight 1 0, pilotWeight 1 1, pilotWeight 1 2, 0],
      ![pilotWeight 2 0, pilotWeight 2 1, 0, pilotWeight 2 2]] : Fin 3 → Fin 4 → ℝ) p

/-- Pool masses after giving each pilot one third of the outer weight. -/
def weight (i : Fin 4) : ℝ :=
  ∑ p, expandedPilot p i / 3

def circuit : Fin 4 → ℝ := ![7, -16, 21, -12]

/-- All three pilots have positive masses and attain the exact nominal moments. -/
theorem exact_pilots (p : Fin 3) :
    (∀ j, 0 < pilotWeight p j) ∧ (∑ j, pilotWeight p j) = 1 ∧
      (∑ j, pilotWeight p j • quadraticSupportColumn (node (pilotIndex p j))) =
        eulerPowerMomentVector 1 quadraticSupportDegree + pilotRadius • quadraticSupportPilotDirection p := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases p <;> fin_cases j <;> norm_num [pilotWeight, pilotRadius]
  · fin_cases p <;> norm_num [pilotWeight, pilotRadius, Fin.sum_univ_three]
  · ext i
    fin_cases p <;> fin_cases i <;>
      norm_num [pilotWeight, pilotRadius, pilotIndex, node, quadraticSupportColumn,
        quadraticSupportPilotDirection, quadratic_support_target, Fin.sum_univ_three,
        PiLp.add_apply, PiLp.smul_apply]

private theorem weight_expand :
    weight = ![1 / 6 - 2 * pilotRadius / 5, 4 / 21 + 32 * pilotRadius / 35,
      1 / 2 - 6 * pilotRadius / 5, 1 / 7 + 24 * pilotRadius / 35] := by
  funext j
  fin_cases j <;> norm_num [weight, expandedPilot, pilotWeight, Fin.sum_univ_three] <;> ring

/-- The pooled law already has all three exact rows, including mass one. -/
theorem grouped_law :
    (∀ j, 0 < weight j) ∧
      ∀ k : Fin 3, (∑ j, weight j * node j ^ k.val) = (![1, 1 / 2, 1 / 3] : Fin 3 → ℝ) k := by
  rw [weight_expand]
  constructor
  · intro j
    fin_cases j <;> norm_num [pilotRadius]
  · intro k
    fin_cases k <;> norm_num [node, Fin.sum_univ_four] <;> ring

/-- Subtracting the common minimum ratio preserves the rows and removes
both of the positive-circuit nodes. -/
theorem simultaneous_elimination :
    (∀ k : Fin 3, ∑ j, circuit j * node j ^ k.val = 0) ∧
      (∀ j, 0 < circuit j ↔ j = 0 ∨ j = 2) ∧
      weight 0 / circuit 0 = weight 2 / circuit 2 ∧
      (fun j => weight j - (weight 0 / circuit 0) * circuit j) = ![0, 4 / 7, 0, 3 / 7] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [circuit, node, Fin.sum_univ_four]
  · intro j
    fin_cases j <;> norm_num [circuit, Fin.ext_iff]
  · rw [weight_expand]
    norm_num [circuit]
    ring
  · rw [weight_expand]
    funext j
    fin_cases j <;> norm_num [circuit] <;> ring

end QuadraticSupportRatioTie

/-- The rate pair and three rational nodes for the thin selected basis. -/
def thinSupportDegree (D : ℕ) : Fin 2 → ℕ := ![1, D]

def thinSupportNode (D : ℕ) : Fin 3 → ℝ := ![unitDegreeCutoff D, 1 / 2, 1]

/-- The true evaluation matrix, including its mass row. -/
def thinSupportMatrix (D : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => thinSupportNode D j ^ (![0, 1, D] : Fin 3 → ℕ) i

def thinSupportTarget (D : ℕ) : Fin 3 → ℝ := ![1, eulerPowerMoment 1 1, eulerPowerMoment 1 D]

/-- Each weight is its Cramer numerator divided by the evaluation determinant. -/
def thinSupportWeight (D : ℕ) (j : Fin 3) : ℝ :=
  (thinSupportMatrix D).cramer (thinSupportTarget D) j / (thinSupportMatrix D).det

private theorem thin_support_second_target (D : ℕ) :
    eulerPowerMoment 1 D = 1 / ((D : ℝ) + 1) := by
  simp [eulerPowerMoment, add_comm, one_div]

/-- The determinant and all Cramer numerators are explicit in the two sparse
powers. The middle numerator is exactly half the first node's power. -/
theorem thin_support_det_cramer_identities {D : ℕ} (hD : 4 ≤ D) :
    let A := unitDegreeCutoff D ^ D
    let B := (1 / 2 : ℝ) ^ D
    let d := (D : ℝ)
    (thinSupportMatrix D).det = 1 / (2 * d) - (d + 1) / (2 * d) * B + A / 2 ∧
      (thinSupportMatrix D).cramer (thinSupportTarget D) =
        ![(1 / (d + 1) - B) / 2, A / 2, (1 / (d + 1) - B) / (2 * d)] := by
  dsimp only
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hs : ((D : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · norm_num [Matrix.det_fin_three, thinSupportMatrix, thinSupportNode]
    generalize unitDegreeCutoff D ^ D = A
    generalize (1 / 2 : ℝ) ^ D = B
    unfold unitDegreeCutoff
    field_simp [hd.ne']
    ring
  · ext j
    fin_cases j <;>
      norm_num [Matrix.cramer_apply, Matrix.det_fin_three, Matrix.updateCol_apply,
        thinSupportMatrix, thinSupportNode, thinSupportTarget, thin_support_second_target, Fin.ext_iff]
    all_goals
      generalize unitDegreeCutoff D ^ D = A
      generalize (1 / 2 : ℝ) ^ D = B
      try unfold unitDegreeCutoff
      field_simp [hd.ne', hs]
      ring

theorem thin_support_cramer_sum (D : ℕ) :
    (∑ j, (thinSupportMatrix D).cramer (thinSupportTarget D) j) = (thinSupportMatrix D).det := by
  simpa [Matrix.mulVec, dotProduct, thinSupportMatrix, thinSupportTarget] using
    congrFun (Matrix.mulVec_cramer (thinSupportMatrix D) (thinSupportTarget D)) 0

private theorem thin_support_base_bounds {D : ℕ} (hD : 4 ≤ D) :
    3 / 8 ≤ unitDegreeCutoff D ∧ unitDegreeCutoff D < 1 / 2 := by
  have hd : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : 0 < 2 * (D : ℝ) := by linarith only [hd]
  unfold unitDegreeCutoff
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [hd]
  · apply (div_lt_iff₀ hp).mpr
    linarith

private theorem thin_support_half_pow_bound {D : ℕ} (hD : 4 ≤ D) :
    ((D : ℝ) + 1) * (1 / 2 : ℝ) ^ D ≤ 5 / 16 := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D _ ih =>
    rw [Nat.cast_succ, pow_succ]
    have half : ((D : ℝ) + 1 + 1) * (1 / 2) ≤ (D : ℝ) + 1 := by
      linarith only [Nat.cast_nonneg (α := ℝ) D]
    calc
      _ = (((D : ℝ) + 1 + 1) * (1 / 2)) * (1 / 2 : ℝ) ^ D := by ring
      _ ≤ ((D : ℝ) + 1) * (1 / 2 : ℝ) ^ D := mul_le_mul_of_nonneg_right half (by positivity)
      _ ≤ _ := ih

private theorem thin_support_power_bounds {D : ℕ} (hD : 4 ≤ D) :
    0 < unitDegreeCutoff D ^ D ∧ unitDegreeCutoff D ^ D ≤ (1 / 2 : ℝ) ^ D := by
  obtain ⟨lower, upper⟩ := thin_support_base_bounds hD
  have pos := (show (0 : ℝ) < 3 / 8 by norm_num).trans_le lower
  exact ⟨pow_pos pos _, pow_le_pow_left₀ pos.le upper.le _⟩

/-- The evaluation determinant is positive and remains of order `1 / D`. -/
theorem thin_support_det_bounds {D : ℕ} (hD : 4 ≤ D) :
    1 / (4 * (D : ℝ)) ≤ (thinSupportMatrix D).det ∧
      (thinSupportMatrix D).det ≤ 1 / (D : ℝ) := by
  let A := unitDegreeCutoff D ^ D
  let B := (1 / 2 : ℝ) ^ D
  let d := (D : ℝ)
  let J := (thinSupportMatrix D).det
  have hd : 0 < d := Nat.cast_pos.mpr (by omega)
  have hp : 0 < 2 * d := by positivity
  obtain ⟨identity, _⟩ := thin_support_det_cramer_identities hD
  have scale : J * (2 * d) = 1 - (d + 1) * B + A * d := by
    dsimp only [J, A, B, d]
    rw [identity]
    field_simp [hd.ne']
  have a_bound : 0 < A ∧ A ≤ B := thin_support_power_bounds hD
  have b_bound : (d + 1) * B ≤ 5 / 16 := thin_support_half_pow_bound hD
  have lower : 1 / 2 ≤ J * (2 * d) := by
    rw [scale]
    linarith only [b_bound, mul_nonneg a_bound.1.le hd.le]
  have upper : J * (2 * d) ≤ 2 := by
    rw [scale]
    have pos : 0 ≤ B := by dsimp [B]; positivity
    have grow := mul_le_mul_of_nonneg_right (show d ≤ d + 1 by linarith) pos
    have term := mul_le_mul_of_nonneg_right a_bound.2 hd.le
    linarith only [term, grow]
  change 1 / (4 * d) ≤ J ∧ J ≤ 1 / d
  rw [show 1 / (4 * d) = (1 / 2) / (2 * d) by field_simp [hd.ne']; ring,
    show 1 / d = 2 / (2 * d) by field_simp [hd.ne']]
  exact ⟨(div_le_iff₀ hp).mpr lower, (le_div_iff₀ hp).mpr upper⟩

/-- The positive Cramer signs need only a comparison of the half-base power
with the second Euler target and positivity at the first node. -/
theorem thin_support_cramer_pos {D : ℕ} (hD : 4 ≤ D) (j : Fin 3) :
    0 < (thinSupportMatrix D).cramer (thinSupportTarget D) j := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hs : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have half_bound : (1 / 2 : ℝ) ^ D < 1 / ((D : ℝ) + 1) := by
    apply (lt_div_iff₀ hs).mpr
    rw [mul_comm]
    exact (thin_support_half_pow_bound hD).trans_lt (by norm_num)
  have diff := sub_pos.mpr half_bound
  have a_pos := (thin_support_power_bounds hD).1
  rw [(thin_support_det_cramer_identities hD).2]
  fin_cases j
  · exact div_pos diff (by norm_num)
  · exact div_pos a_pos (by norm_num)
  · exact div_pos diff (by positivity)

private theorem thin_support_det_pos {D : ℕ} (hD : 4 ≤ D) : 0 < (thinSupportMatrix D).det := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  exact (by positivity : (0 : ℝ) < 1 / (4 * (D : ℝ))).trans_le (thin_support_det_bounds hD).1

private theorem thin_support_eval {D : ℕ} (hD : 4 ≤ D) :
    (thinSupportMatrix D).mulVec (thinSupportWeight D) = thinSupportTarget D := by
  have det_pos := thin_support_det_pos hD
  have w : thinSupportWeight D = (thinSupportMatrix D).det⁻¹ •
      (thinSupportMatrix D).cramer (thinSupportTarget D) := by
    funext j
    simp [thinSupportWeight, div_eq_mul_inv, mul_comm]
  rw [w, Matrix.mulVec_smul, Matrix.mulVec_cramer, ← smul_assoc, smul_eq_mul,
    inv_mul_cancel₀ det_pos.ne', one_smul]

/-- The selected ordered nodes give a positive Euler law at cutoff `1/4`. -/
theorem thin_support_cutoff_law {D : ℕ} (hD : 4 ≤ D) :
    TransformedCutoffLaw 1 1 D (1 / 4) (thinSupportNode D) (thinSupportWeight D) ∧
      (∀ j, 0 < thinSupportWeight D j) ∧ StrictMono (thinSupportNode D) := by
  have det_pos := thin_support_det_pos hD
  have positive (j : Fin 3) : 0 < thinSupportWeight D j :=
    div_pos (thin_support_cramer_pos hD j) det_pos
  have rows := thin_support_eval hD
  obtain ⟨lower, upper⟩ := thin_support_base_bounds hD
  refine ⟨⟨fun j => (positive j).le, ?_, ?_, ?_, ?_⟩, positive, ?_⟩
  · simpa [Matrix.mulVec, dotProduct, thinSupportMatrix, thinSupportTarget] using congrFun rows 0
  · intro j
    refine ⟨?_, ?_⟩
    · fin_cases j
      · exact ⟨(by norm_num : (0 : ℝ) < 3 / 8).trans_le lower, upper.le.trans (by norm_num)⟩
      · norm_num [thinSupportNode, mem_Ioc]
      · norm_num [thinSupportNode, mem_Ioc]
    · rw [pow_one]
      fin_cases j
      · exact (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8).trans lower
      · norm_num [thinSupportNode]
      · norm_num [thinSupportNode]
  · simpa [Matrix.mulVec, dotProduct, thinSupportMatrix, thinSupportTarget, mul_comm] using congrFun rows 1
  · simpa [Matrix.mulVec, dotProduct, thinSupportMatrix, thinSupportTarget, mul_comm] using congrFun rows 2
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    · exact upper
    · change (1 / 2 : ℝ) < 1
      norm_num

/-- The middle mass is exponentially small in the numerical degree. -/
theorem thin_support_middle_weight_le {D : ℕ} (hD : 4 ≤ D) :
    thinSupportWeight D 1 ≤ 2 * (D : ℝ) * (1 / 2 : ℝ) ^ D := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  unfold thinSupportWeight
  rw [(thin_support_det_cramer_identities hD).2]
  change (unitDegreeCutoff D ^ D / 2) / (thinSupportMatrix D).det ≤ _
  apply (div_le_iff₀ (thin_support_det_pos hD)).mpr
  calc
    _ ≤ (1 / 2 : ℝ) ^ D / 2 := div_le_div_of_nonneg_right (thin_support_power_bounds hD).2 (by norm_num)
    _ = (2 * (D : ℝ) * (1 / 2 : ℝ) ^ D) * (1 / (4 * (D : ℝ))) := by
      field_simp [hd.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (thin_support_det_bounds hD).1 (by positivity)

/-- The ambient moment hull has the polynomial-scale ball supplied by the
cutoff promise. -/
theorem thin_support_hull_ball {D : ℕ} (hD : 4 ≤ D) :
    closedBall (eulerPowerMomentVector 1 (thinSupportDegree D)) ((1 / 2 : ℝ) ^ 22 / (D : ℝ) ^ 5) ⊆
      eulerPowerMomentHull 0 (thinSupportDegree D) := by
  have law := (thin_support_cutoff_law hD).1
  have improved : eulerPowerMomentVector 1 (thinSupportDegree D) ∈
      eulerPowerMomentHull (1 / 4) (thinSupportDegree D) := by
    refine eulerPowerMomentVector_mem_hull_of_power_moments (thinSupportDegree D)
      (thinSupportNode D) (thinSupportWeight D) ?_ law.nonneg law.mass ?_
    · intro j
      exact ⟨by simpa only [pow_one] using (law.support j).2, (law.support j).1.2⟩
    · intro i
      fin_cases i
      · exact law.moment_k
      · exact law.moment_n
  have degree_pos (i : Fin 2) : 0 < thinSupportDegree D i := by
    fin_cases i
    · change 0 < (1 : ℕ)
      decide
    · change 0 < D
      omega
  have degree_bound (i : Fin 2) : thinSupportDegree D i ≤ D := by
    fin_cases i
    · change 1 ≤ D
      omega
    · rfl
  have degree_inj : Function.Injective (thinSupportDegree D) := by
    intro i j eq
    fin_cases i <;> fin_cases j
    · rfl
    · change 1 = D at eq
      omega
    · change D = 1 at eq
      omega
    · rfl
  have ball := closedBall_subset_eulerPowerMomentHull_of_slack
    (γ := 1) (b := 0) (c := 1 / 4) (Δ := 1 / 4) (D := D) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (thinSupportDegree D)
    degree_pos degree_bound degree_inj improved
  have hd : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < D := by linarith only [hd]
  have hmin : min (min (1 / 4 : ℝ) 1) (D : ℝ)⁻¹ = (D : ℝ)⁻¹ := by
    rw [min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1), min_eq_right]
    rw [← one_div, div_le_iff₀ hp]
    linarith only [hd]
  have radius : (((D : ℝ)⁻¹ / (2 * 2)) / 4) ^ (2 * 2 : ℕ) / (8 * 1 * 2 ^ 3 * (D : ℝ)) =
      (1 / 2 : ℝ) ^ 22 / (D : ℝ) ^ 5 := by
    norm_num
    field_simp [hp.ne']
    norm_num
  simpa only [hmin, Nat.cast_ofNat, radius] using ball

private theorem thin_support_fraction_pow_lower {D : ℕ} (hD : 2 ≤ D) :
    (1 / 4 : ℝ) ≤ (((D : ℝ) - 1) / (D : ℝ)) ^ D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    let d := (D : ℝ)
    let q := (d - 1) / d
    let r := d / (d + 1)
    let t := 1 / ((d - 1) * (d + 1))
    have hd : (2 : ℝ) ≤ d := by
      dsimp only [d]
      exact_mod_cast hD
    have hp : 0 < d := by linarith only [hd]
    have hm : 0 < d - 1 := by linarith only [hd]
    have hs : 0 < d + 1 := by positivity
    have hq : 0 ≤ q := div_nonneg hm.le hp.le
    have hr : 0 ≤ r := div_nonneg hp.le hs.le
    have ht : 0 < t := div_pos zero_lt_one (mul_pos hm hs)
    have ratio : q * (1 + t) = r := by
      dsimp only [q, r, t]
      field_simp [hp.ne', hm.ne', hs.ne']
      ring
    have norm : (1 + 1 / d) * r = 1 := by
      dsimp only [r]
      field_simp [hp.ne', hs.ne']
    have term : 1 / d ≤ d * t := by
      dsimp only [t]
      rw [mul_one_div]
      apply (le_div_iff₀ (mul_pos hm hs)).mpr
      calc
        _ = ((d - 1) * (d + 1)) / d := by ring
        _ ≤ d := (div_le_iff₀ hp).mpr (by nlinarith)
    have start : 1 + 1 / d ≤ 1 + d * t := by linarith only [term]
    have ht' : -2 ≤ t := by linarith only [ht]
    have bernoulli : 1 + 1 / d ≤ (1 + t) ^ D := start.trans (one_add_mul_le_pow ht' D)
    rw [Nat.cast_succ, add_sub_cancel_right]
    change (1 / 4 : ℝ) ≤ r ^ (D + 1)
    calc
      _ ≤ q ^ D := ih
      _ = q ^ D * ((1 + 1 / d) * r) := by rw [norm, mul_one]
      _ ≤ q ^ D * ((1 + t) ^ D * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bernoulli hr) (pow_nonneg hq _)
      _ = r ^ (D + 1) := by rw [← mul_assoc, ← mul_pow, ratio, pow_succ]

/-- The first node's power is at least a quarter of the half-base power. -/
theorem thin_support_first_power_lower {D : ℕ} (hD : 4 ≤ D) :
    (1 / 2 : ℝ) ^ D / 4 ≤ unitDegreeCutoff D ^ D := by
  have hp : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have split : ((D : ℝ) - 1) / (D : ℝ) * (1 / 2) = unitDegreeCutoff D := by
    unfold unitDegreeCutoff
    field_simp [hp.ne']
  calc
    _ = (1 / 4) * (1 / 2 : ℝ) ^ D := by ring
    _ ≤ (((D : ℝ) - 1) / (D : ℝ)) ^ D * (1 / 2 : ℝ) ^ D :=
      mul_le_mul_of_nonneg_right (thin_support_fraction_pow_lower (by omega)) (by positivity)
    _ = _ := by rw [← mul_pow, split]

/-- The upper estimate has the same degree and power factors as the lower estimate. -/
theorem thin_support_middle_weight_ge {D : ℕ} (hD : 4 ≤ D) :
    (D : ℝ) * (1 / 2 : ℝ) ^ D / 8 ≤ thinSupportWeight D 1 := by
  have hp : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  unfold thinSupportWeight
  rw [(thin_support_det_cramer_identities hD).2]
  change _ ≤ (unitDegreeCutoff D ^ D / 2) / (thinSupportMatrix D).det
  apply (le_div_iff₀ (thin_support_det_pos hD)).mpr
  calc
    _ ≤ ((D : ℝ) * (1 / 2 : ℝ) ^ D / 8) * (1 / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left (thin_support_det_bounds hD).2 (by positivity)
    _ = ((1 / 2 : ℝ) ^ D / 4) / 2 := by
      field_simp [hp.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (thin_support_first_power_lower hD) (by norm_num)

/-- No fixed positive constant times a power of the ambient ball radius
uniformly lower bounds the middle mass of these selected bases. -/
theorem thin_support_middle_eventually_lt_radius_pow (k : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ D : ℕ in atTop,
      thinSupportWeight D 1 < C * (((1 / 2 : ℝ) ^ 22 / (D : ℝ) ^ 5) ^ k) := by
  let c := (1 / 2 : ℝ) ^ 22
  have radius_pos : 0 < C * c ^ k := by dsimp only [c]; positivity
  have geom := tendsto_pow_const_mul_const_pow_of_lt_one (5 * k + 1)
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have limit : Tendsto (fun D : ℕ => 2 * ((D : ℝ) ^ (5 * k + 1) * (1 / 2 : ℝ) ^ D)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul geom
  have small : ∀ᶠ D : ℕ in atTop, 2 * ((D : ℝ) ^ (5 * k + 1) * (1 / 2 : ℝ) ^ D) < C * c ^ k :=
    limit.eventually (gt_mem_nhds radius_pos)
  filter_upwards [eventually_ge_atTop (4 : ℕ), small] with D hD hsmall
  have hpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  apply (thin_support_middle_weight_le hD).trans_lt
  change 2 * (D : ℝ) * (1 / 2 : ℝ) ^ D < C * ((c / (D : ℝ) ^ 5) ^ k)
  have scale : C * ((c / (D : ℝ) ^ 5) ^ k) = (C * c ^ k) / (D : ℝ) ^ (5 * k) := by
    rw [div_pow, ← mul_div_assoc, ← pow_mul (D : ℝ) 5 k]
  rw [scale]
  apply (lt_div_iff₀ (pow_pos hpos _)).mpr
  have product : (2 * (D : ℝ) * (1 / 2 : ℝ) ^ D) * (D : ℝ) ^ (5 * k) =
      2 * ((D : ℝ) ^ (5 * k + 1) * (1 / 2 : ℝ) ^ D) := by
    rw [pow_succ (D : ℝ) (5 * k)]
    ring
  rw [product]
  exact hsmall

/-- The parametric proof applies at degree `2^64` without evaluating either sparse power. -/
theorem thin_support_degree_2_pow_64 :
    (∀ j, 0 < thinSupportWeight (2 ^ 64) j) ∧
      thinSupportWeight (2 ^ 64) 1 ≤ 2 * ((2 ^ 64 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 ^ 64 : ℕ) :=
  ⟨(thin_support_cutoff_law (D := 2 ^ 64) (by norm_num)).2.1,
    thin_support_middle_weight_le (by norm_num)⟩

/-- info: 'Max.LossRelative.quadratic_support_cutoff_promise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_support_cutoff_promise

/-- info: 'Max.LossRelative.quadratic_support_exact_pilots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_support_exact_pilots

/-- info: 'Max.LossRelative.quadratic_support_pool_ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_support_pool_ball

/-- info: 'Max.LossRelative.quadratic_support_no_positive_triple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_support_no_positive_triple

/-- info: 'Max.LossRelative.quadratic_support_mixed_anchor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_support_mixed_anchor

/-- info: 'Max.LossRelative.QuadraticSupportRatioTie.exact_pilots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticSupportRatioTie.exact_pilots

/-- info: 'Max.LossRelative.QuadraticSupportRatioTie.grouped_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticSupportRatioTie.grouped_law

/-- info: 'Max.LossRelative.QuadraticSupportRatioTie.simultaneous_elimination' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticSupportRatioTie.simultaneous_elimination

/-- info: 'Max.LossRelative.thin_support_det_cramer_identities' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_det_cramer_identities

/-- info: 'Max.LossRelative.thin_support_cutoff_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_cutoff_law

/-- info: 'Max.LossRelative.thin_support_hull_ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_hull_ball

/-- info: 'Max.LossRelative.thin_support_middle_weight_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_middle_weight_le

/-- info: 'Max.LossRelative.thin_support_middle_weight_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_middle_weight_ge

/-- info: 'Max.LossRelative.thin_support_middle_eventually_lt_radius_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_middle_eventually_lt_radius_pow

/-- info: 'Max.LossRelative.thin_support_degree_2_pow_64' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_degree_2_pow_64

end

end Max.LossRelative
