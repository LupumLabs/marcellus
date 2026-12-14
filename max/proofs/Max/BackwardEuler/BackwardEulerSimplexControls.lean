import Max.BackwardEuler.BackwardEulerMomentSupportControls

/-! # Exact cubic controls for selecting Euler moment simplices -/

namespace Max.LossRelative

open Set Metric
open scoped BigOperators InnerProductSpace

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

private theorem sum_fin_five {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ j, f j) = f 0 + (f 1 + f 2 + f 3 + f 4) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  rfl

/-- The three degrees in the five-node obstruction and its repair. -/
def cubicSupportDegree : Fin 3 → ℕ := ![1, 2, 3]

def cubicSupportPool : Fin 5 → ℝ := ![0, 3 / 10, 9 / 16, 33 / 40, 1]

def cubicSupportColumn (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, x ^ 2, x ^ 3]

theorem cubic_support_pool_order :
    (∀ j, cubicSupportPool j ∈ Icc 0 1) ∧ StrictMono cubicSupportPool := by
  constructor
  · intro j
    fin_cases j <;> norm_num [cubicSupportPool, mem_Icc]
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j <;> norm_num [cubicSupportPool]

private theorem cubic_support_target :
    eulerPowerMomentVector (7 / 11) cubicSupportDegree =
      WithLp.toLp 2 ![(11 / 18 : ℝ), 11 / 25, 11 / 32] := by
  ext i
  fin_cases i <;> norm_num [eulerPowerMomentVector, eulerPowerMoment, cubicSupportDegree]

/-- The two nodes at and above the improved cutoff already match the Euler target. -/
theorem cubic_support_cutoff_law :
    let node : Fin 2 → ℝ := ![3 / 10, 33 / 40]
    let weight : Fin 2 → ℝ := ![11 / 27, 16 / 27]
    (∀ j, node j ∈ Icc (3 / 10) 1 ∧ node j ∈ range cubicSupportPool ∧ 0 < weight j) ∧
      (∑ j, weight j) = 1 ∧
      ∀ i, (∑ j, weight j * node j ^ cubicSupportDegree i) =
        eulerPowerMoment (7 / 11) (cubicSupportDegree i) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨by norm_num [mem_Icc], ⟨1, rfl⟩, by norm_num⟩
    · exact ⟨by norm_num [mem_Icc], ⟨3, rfl⟩, by norm_num⟩
  · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, cubicSupportDegree, eulerPowerMoment]

theorem cubic_support_cutoff_promise :
    eulerPowerMomentVector (7 / 11) cubicSupportDegree ∈
      eulerPowerMomentHull (3 / 10) cubicSupportDegree := by
  obtain ⟨support, mass, rows⟩ := cubic_support_cutoff_law
  exact eulerPowerMomentVector_mem_hull_of_power_moments cubicSupportDegree
    ![3 / 10, 33 / 40] ![11 / 27, 16 / 27] (fun j => (support j).1)
    (fun j => (support j).2.2.le) mass rows

private theorem cubic_support_pooled_masses (w : Fin 5 → ℝ)
    (mass : ∑ j, w j = 1)
    (first : ∑ j, w j * cubicSupportPool j = 11 / 18)
    (second : ∑ j, w j * cubicSupportPool j ^ 2 = 11 / 25)
    (third : ∑ j, w j * cubicSupportPool j ^ 3 = 11 / 32) :
    w 2 = (2816 / 343) * w 0 ∧ w 4 = (891 / 343) * w 0 ∧ w 3 = (16 / 11) * w 1 := by
  norm_num [sum_fin_five, cubicSupportPool] at mass first second third
  exact ⟨by linarith only [mass, first, second, third],
    by linarith only [mass, first, second, third], by linarith only [mass, first, second, third]⟩

/-- Among all laws matching the target on this pool, nodes `0,2,4` vanish together
and nodes `1,3` vanish together. Four distinct pool nodes therefore cannot all
have positive mass. The order of the submitted nodes is immaterial. -/
theorem cubic_support_no_positive_tetrahedron {node weight : Fin 4 → ℝ}
    (distinct : Function.Injective node) (support : range node ⊆ range cubicSupportPool)
    (positive : ∀ j, 0 < weight j) (mass : ∑ j, weight j = 1)
    (moments : ∀ i, (∑ j, weight j * node j ^ cubicSupportDegree i) =
      eulerPowerMoment (7 / 11) (cubicSupportDegree i)) : False := by
  have belongs (j : Fin 4) : node j ∈ range cubicSupportPool := support ⟨j, rfl⟩
  choose index index_eq using belongs
  have injective : Function.Injective index := fun i j eq =>
    distinct ((index_eq i).symm.trans (eq ▸ index_eq j))
  let w (i : Fin 5) := ∑ j, if index j = i then weight j else 0
  have evaluate (f : Fin 5 → ℝ) : ∑ i, w i * f i = ∑ j, weight j * f (index j) := by
    simp only [w, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have pooledMass : ∑ i, w i = 1 := by simpa only [mul_one, mass] using evaluate (fun _ => 1)
  have pooledMoments (i : Fin 3) :
      (∑ j, w j * cubicSupportPool j ^ cubicSupportDegree i) =
        eulerPowerMoment (7 / 11) (cubicSupportDegree i) := by
    rw [evaluate]
    simpa only [index_eq] using moments i
  have first : ∑ j, w j * cubicSupportPool j = 11 / 18 := by
    have h := pooledMoments 0
    norm_num [cubicSupportDegree, eulerPowerMoment] at h
    exact h
  have second : ∑ j, w j * cubicSupportPool j ^ 2 = 11 / 25 := by
    have h := pooledMoments 1
    norm_num [cubicSupportDegree, eulerPowerMoment] at h
    exact h
  have third : ∑ j, w j * cubicSupportPool j ^ 3 = 11 / 32 := by
    have h := pooledMoments 2
    norm_num [cubicSupportDegree, eulerPowerMoment] at h
    exact h
  obtain ⟨triple02, triple04, pair13⟩ := cubic_support_pooled_masses w pooledMass first second third
  let s := Finset.univ.image index
  have card : s.card = 4 := by simp [s, Finset.card_image_of_injective _ injective]
  have zero_iff (i : Fin 5) : w i = 0 ↔ i ∉ s := by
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
  have mem02 : (2 : Fin 5) ∈ s ↔ (0 : Fin 5) ∈ s := by
    rw [← not_iff_not, ← zero_iff, ← zero_iff, triple02, mul_eq_zero]
    norm_num
  have mem04 : (4 : Fin 5) ∈ s ↔ (0 : Fin 5) ∈ s := by
    rw [← not_iff_not, ← zero_iff, ← zero_iff, triple04, mul_eq_zero]
    norm_num
  have mem13 : (3 : Fin 5) ∈ s ↔ (1 : Fin 5) ∈ s := by
    rw [← not_iff_not, ← zero_iff, ← zero_iff, pair13, mul_eq_zero]
    norm_num
  have count : (∑ i : Fin 5, if i ∈ s then 1 else 0) = (4 : ℕ) := by
    simp [Finset.sum_ite_mem, card]
  rw [sum_fin_five] at count
  by_cases h0 : (0 : Fin 5) ∈ s <;> by_cases h1 : (1 : Fin 5) ∈ s <;>
    simp [h0, h1, mem02, mem04, mem13] at count

private theorem affine_nonneg_of_closedBall {y a : EuclideanSpace ℝ (Fin 3)} {r b : ℝ}
    (coeff : Fin 3 → ℝ) (near : y ∈ closedBall a r) (hb : 0 ≤ b)
    (clearance : r ^ 2 * (∑ i, coeff i ^ 2) ≤ b ^ 2) :
    0 ≤ b + ∑ i, coeff i * (y - a) i := by
  have near' : ‖y - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using near
  have nearSq : (∑ i, (y - a) i ^ 2) ≤ r ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans near')).mpr near'
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coeff (fun i => (y - a) i)
  have normSqNonneg : 0 ≤ ∑ i, coeff i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have prod := mul_le_mul_of_nonneg_left nearSq normSqNonneg
  have bound : |∑ i, coeff i * (y - a) i| ≤ b := by
    apply (sq_le_sq₀ (abs_nonneg _) hb).mp
    rw [sq_abs]
    linarith only [cs, prod, clearance]
  linarith only [(abs_le.mp bound).1]

/-- Positive scales from the two disjoint laws. With alternating signs they
give the affine dependence of the pool columns. -/
private def cubicPoolScale : Fin 5 → ℝ := ![343 / 4050, 11 / 27, 1408 / 2025, 16 / 27, 11 / 50]

private def cubicPoolShift : Fin 5 → Fin 3 → ℝ :=
  ![![-281700 / 3773, 540000 / 3773, -320000 / 3773],
    ![1350 / 49, -44400 / 539, 32000 / 539],
    ![-450 / 49, 22500 / 539, -20000 / 539],
    ![1350 / 539, -6900 / 539, 8000 / 539],
    ![0, 0, 0]]

private def cubicPoolCenter : Fin 5 → ℝ := ![0, 1, 0, 1, 0]

private def cubicPoolValue (displacement : EuclideanSpace ℝ (Fin 3)) (j : Fin 5) : ℝ :=
  cubicPoolCenter j + ∑ i, cubicPoolShift j i * displacement i

private def cubicPoolWeight (displacement : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 5) : ℝ :=
  cubicPoolScale j * (cubicPoolValue displacement j + (![1, -1, 1, -1, 1] : Fin 5 → ℝ) j * t)

private theorem cubic_pool_weight_rows (y : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let a := eulerPowerMomentVector (7 / 11) cubicSupportDegree
    let w := cubicPoolWeight (y - a) t
    (∑ j, w j) = 1 ∧
      (∑ j, w j • cubicSupportColumn (cubicSupportPool j)) = y := by
  dsimp only
  rw [cubic_support_target]
  constructor
  · norm_num [sum_fin_five, Fin.sum_univ_three, cubicPoolWeight, cubicPoolValue, cubicPoolCenter,
      cubicPoolShift, cubicPoolScale, PiLp.sub_apply]
    ring
  · ext i
    fin_cases i <;>
      norm_num [sum_fin_five, Fin.sum_univ_three, cubicPoolWeight, cubicPoolValue, cubicPoolCenter,
        cubicPoolShift, cubicPoolScale, cubicSupportColumn, cubicSupportPool, PiLp.smul_apply,
        PiLp.sub_apply] <;> (ring_nf <;> rfl)

/-- A radius `1/200` Euclidean ball lies in the unchanged five-node pool hull.
The affine weights have one free scalar. The six pair inequalities ensure that
all lower bounds on this scalar are below both upper bounds. -/
theorem cubic_support_pool_ball :
    closedBall (eulerPowerMomentVector (7 / 11) cubicSupportDegree) (1 / 200) ⊆
      convexHull ℝ (range fun j => cubicSupportColumn (cubicSupportPool j)) := by
  intro y near
  let a := eulerPowerMomentVector (7 / 11) cubicSupportDegree
  let s := cubicPoolValue (y - a)
  let lower : Fin 3 → Fin 5 := ![0, 2, 4]
  let upper : Fin 2 → Fin 5 := ![1, 3]
  have bounds (j : Fin 3) (k : Fin 2) : -s (lower j) ≤ s (upper k) := by
    have center : cubicPoolCenter (lower j) + cubicPoolCenter (upper k) = 1 := by
      fin_cases j <;> fin_cases k <;> norm_num [lower, upper, cubicPoolCenter]
    have clearance : (1 / 200 : ℝ) ^ 2 *
        (∑ i, (cubicPoolShift (lower j) i + cubicPoolShift (upper k) i) ^ 2) ≤ 1 ^ 2 := by
      fin_cases j <;> fin_cases k <;> norm_num [lower, upper, cubicPoolShift, Fin.sum_univ_three]
    have inward := affine_nonneg_of_closedBall _ near (by norm_num : (0 : ℝ) ≤ 1) clearance
    simp only [add_mul, Finset.sum_add_distrib] at inward
    dsimp only [s, cubicPoolValue]
    linarith only [center, inward]
  let t := max (-s 0) (max (-s 2) (-s 4))
  have t0 : -s 0 ≤ t := le_max_left _ _
  have t2 : -s 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have t4 : -s 4 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have t1 : t ≤ s 1 :=
    max_le (bounds 0 0) (max_le (bounds 1 0) (bounds 2 0))
  have t3 : t ≤ s 3 :=
    max_le (bounds 0 1) (max_le (bounds 1 1) (bounds 2 1))
  obtain ⟨mass, rows⟩ := cubic_pool_weight_rows y t
  refine mem_convexHull_of_exists_fintype (cubicPoolWeight (y - a) t)
    (fun j => cubicSupportColumn (cubicSupportPool j)) ?_ mass (fun j => ⟨j, rfl⟩) rows
  intro j
  apply mul_nonneg
  · fin_cases j <;> norm_num [cubicPoolScale]
  · change 0 ≤ s j + (![1, -1, 1, -1, 1] : Fin 5 → ℝ) j * t
    fin_cases j
    · change 0 ≤ s 0 + 1 * t
      linarith only [t0]
    · change 0 ≤ s 1 + (-1) * t
      linarith only [t1]
    · change 0 ≤ s 2 + 1 * t
      linarith only [t2]
    · change 0 ≤ s 3 + (-1) * t
      linarith only [t3]
    · change 0 ≤ s 4 + 1 * t
      linarith only [t4]

def cubicFreshApexNode : Fin 4 → ℝ := ![0, 3 / 10, 9 / 16, 1199 / 1200]

def cubicFreshApexWeight : Fin 4 → ℝ := ![3724 / 44145, 11 / 7551, 36784 / 53055, 2646000 / 11980081]

/-- The first three nodes come from the original pool, and the last node is
in the original window and outside the pool. -/
theorem cubic_fresh_apex_support :
    (∀ j, cubicFreshApexNode j ∈ Icc 0 1) ∧ StrictMono cubicFreshApexNode ∧
      (∀ j : Fin 3, cubicFreshApexNode j.castSucc ∈ range cubicSupportPool) ∧
      cubicFreshApexNode 3 ∉ range cubicSupportPool := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [mem_Icc, cubicFreshApexNode]
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j <;> norm_num [cubicFreshApexNode]
  · intro j
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨j, eq⟩
    fin_cases j <;> norm_num [cubicFreshApexNode, cubicSupportPool] at eq

/-- The repaired four-node simplex has an exact normalized positive Euler law
for the same target. -/
theorem cubic_fresh_apex_law :
    (∀ j, 0 < cubicFreshApexWeight j) ∧ (∑ j, cubicFreshApexWeight j) = 1 ∧
      ∀ i, (∑ j, cubicFreshApexWeight j * cubicFreshApexNode j ^ cubicSupportDegree i) =
        eulerPowerMoment (7 / 11) (cubicSupportDegree i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [cubicFreshApexWeight]
  · norm_num [cubicFreshApexWeight, Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [cubicFreshApexWeight, cubicFreshApexNode, cubicSupportDegree,
      eulerPowerMoment, Fin.sum_univ_four]

private def cubicFreshApexShift : Fin 4 → Fin 3 → ℝ :=
  ![![-65954 / 10791, 357440 / 32373, -64000 / 10791],
    ![59950 / 5873, -1499200 / 52857, 320000 / 17619],
    ![-38368 / 8253, 498880 / 24759, -128000 / 8253],
    ![72900000 / 131780891, -372600000 / 131780891, 432000000 / 131780891]]

/-- The exact squared clearance from the reported fresh-apex test gives a
Euclidean ball in the repaired simplex. -/
theorem cubic_fresh_apex_ball :
    closedBall (eulerPowerMomentVector (7 / 11) cubicSupportDegree)
      (Real.sqrt (5929 / 3460314842500)) ⊆
      convexHull ℝ (range fun j => cubicSupportColumn (cubicFreshApexNode j)) := by
  intro y near
  let a := eulerPowerMomentVector (7 / 11) cubicSupportDegree
  let w (j : Fin 4) := cubicFreshApexWeight j + ∑ i, cubicFreshApexShift j i * (y - a) i
  refine mem_convexHull_of_exists_fintype w (fun j => cubicSupportColumn (cubicFreshApexNode j))
    ?_ ?_ (fun j => ⟨j, rfl⟩) ?_
  · intro j
    apply affine_nonneg_of_closedBall _ near (cubic_fresh_apex_law.1 j).le
    rw [Real.sq_sqrt (by norm_num)]
    fin_cases j <;> norm_num [cubicFreshApexShift, cubicFreshApexWeight, Fin.sum_univ_three]
  · dsimp only [w]
    norm_num [Fin.sum_univ_four, Fin.sum_univ_three, cubicFreshApexShift, cubicFreshApexWeight]
    ring
  · ext i
    dsimp only [w, a]
    rw [cubic_support_target]
    fin_cases i <;>
      norm_num [Fin.sum_univ_four, Fin.sum_univ_three, cubicFreshApexShift, cubicFreshApexWeight,
        cubicSupportColumn, cubicFreshApexNode, PiLp.smul_apply, PiLp.sub_apply] <;> (ring_nf <;> rfl)

private def thinTriangleColumn (D : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, x ^ D]

/-- The prescribed positive basis at degrees `(1,D)`, in the original moment coordinates. -/
def thinSupportTriangleHull (D : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (range fun j => thinTriangleColumn D (thinSupportNode D j))

/-- The supporting edge opposite `1/2` has the exact signed target distance
shown in the first bound. The triangle radius is exponentially small even
though `thin_support_hull_ball` gives a polynomial radius in the ambient hull. -/
theorem thin_support_triangle_ball_radius_le {D : ℕ} (hD : 4 ≤ D) {r : ℝ} (hr : 0 ≤ r)
    (contained : closedBall (eulerPowerMomentVector 1 (thinSupportDegree D)) r ⊆
      thinSupportTriangleHull D) :
    let v := unitDegreeCutoff D
    r ≤ (v ^ D / 2) / Real.sqrt ((1 - v ^ D) ^ 2 + (1 - v) ^ 2) ∧ r ≤ (1 / 2 : ℝ) ^ D := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let v := unitDegreeCutoff D
  let V := v ^ D
  let a := eulerPowerMomentVector 1 (thinSupportDegree D)
  let g : E := WithLp.toLp 2 ![1 - V, v - 1]
  let score := (innerSL ℝ g).toLinearMap
  let column := thinTriangleColumn D
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hd1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have v_pos : 0 < v := ((thin_support_cutoff_law hD).1.support 0).1.1
  have v_lt : v < 1 / 2 := (thin_support_cutoff_law hD).2.2 (by decide : (0 : Fin 3) < 1)
  have norm_ge : 1 - v ≤ ‖g‖ := by
    have h := PiLp.norm_apply_le g (1 : Fin 2)
    change ‖v - 1‖ ≤ ‖g‖ at h
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith only [v_lt] : v - 1 ≤ 0)] at h
    linarith only [h]
  have norm_pos : 0 < ‖g‖ := by linarith only [norm_ge, v_lt]
  have norm_eq : ‖g‖ = Real.sqrt ((1 - V) ^ 2 + (1 - v) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg g), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change Real.sqrt ((1 - V) ^ 2 + (v - 1) ^ 2) = _
    congr 1
    ring
  have eval (y : E) : score y = (1 - V) * y 0 + (v - 1) * y 1 := by
    change ⟪g, y⟫_ℝ = _
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [g, mul_comm]
  have eval_column (x : ℝ) : score (column x) = (1 - V) * x + (v - 1) * x ^ D := by
    rw [eval]
    rfl
  have edge_endpoints : score (column v) = score (column 1) := by
    rw [eval_column, eval_column, one_pow]
    change (1 - V) * v + (v - 1) * V = _
    ring
  have edge_middle : score (column (1 / 2)) - score (column 1) = (thinSupportMatrix D).det := by
    rw [eval_column, eval_column, one_pow, (thin_support_det_cramer_identities hD).1]
    change (1 - V) * (1 / 2) + (v - 1) * (1 / 2) ^ D - ((1 - V) * 1 + (v - 1) * 1) =
      1 / (2 * (D : ℝ)) - ((D : ℝ) + 1) / (2 * (D : ℝ)) * (1 / 2) ^ D + V / 2
    dsimp only [v, unitDegreeCutoff]
    field_simp [hd.ne']
    ring
  have side : thinSupportTriangleHull D ⊆ {y | score (column 1) ≤ score y} := by
    apply convexHull_min _ (convex_halfSpace_ge score.isLinear _)
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact edge_endpoints.ge
    · have h := (by positivity : (0 : ℝ) ≤ 1 / (4 * (D : ℝ))).trans (thin_support_det_bounds hD).1
      exact sub_nonneg.mp (edge_middle ▸ h)
    · change score (column 1) ≤ score (column 1)
      exact le_rfl
  have a_eq : a = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / ((D : ℝ) + 1)] := by
    ext i
    fin_cases i <;> norm_num [a, eulerPowerMomentVector, eulerPowerMoment, thinSupportDegree, add_comm, one_div]
  have score_a : score a - score (column 1) = V / 2 := by
    rw [a_eq, eval, eval_column, one_pow]
    change (1 - V) * (1 / 2) + (v - 1) * (1 / ((D : ℝ) + 1)) -
      ((1 - V) * 1 + (v - 1) * 1) = V / 2
    dsimp only [v, unitDegreeCutoff]
    field_simp [hd.ne', hd1.ne']
    ring
  have shift_score : score ((r / ‖g‖) • g) = r * ‖g‖ := by
    rw [map_smul, smul_eq_mul]
    change r / ‖g‖ * ⟪g, g⟫_ℝ = r * ‖g‖
    rw [real_inner_self_eq_norm_sq]
    field_simp [norm_pos.ne']
  let y := a - (r / ‖g‖) • g
  have near : y ∈ closedBall a r := by
    rw [mem_closedBall, dist_eq_norm]
    change ‖a - (r / ‖g‖) • g - a‖ ≤ r
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr norm_pos.le), div_mul_cancel₀ _ norm_pos.ne']
  have inward := side (contained near)
  change score (column 1) ≤ score (a - (r / ‖g‖) • g) at inward
  rw [map_sub, shift_score] at inward
  have bound : r * ‖g‖ ≤ V / 2 := by linarith only [inward, score_a]
  constructor
  · change r ≤ (V / 2) / Real.sqrt ((1 - V) ^ 2 + (1 - v) ^ 2)
    rw [← norm_eq]
    exact (le_div_iff₀ norm_pos).mpr bound
  · have half_le : (1 / 2 : ℝ) ≤ ‖g‖ := by linarith only [norm_ge, v_lt]
    have radius_le : r ≤ V := by linarith only [bound, mul_le_mul_of_nonneg_left half_le hr]
    exact radius_le.trans (pow_le_pow_left₀ v_pos.le v_lt.le D)

/-- info: 'Max.LossRelative.cubic_support_no_positive_tetrahedron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_support_no_positive_tetrahedron

/-- info: 'Max.LossRelative.cubic_support_pool_ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_support_pool_ball

/-- info: 'Max.LossRelative.cubic_fresh_apex_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_fresh_apex_law

/-- info: 'Max.LossRelative.cubic_fresh_apex_ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_fresh_apex_ball

/-- info: 'Max.LossRelative.thin_support_triangle_ball_radius_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thin_support_triangle_ball_radius_le

end

end Max.LossRelative
