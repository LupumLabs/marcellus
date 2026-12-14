import Max.Contact.UnilateralWrenchTransferGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Linear point-force transfer in one circular friction cone

The registered Cartesian frame has an oriented normal in coordinate zero and
two tangential coordinates. A target load is split by one linear block per
source. With a common positive friction coefficient and exact force balance,
four boundary loads determine admissibility on the entire cone. Point torques
use the positions in this same frame.
-/

namespace Max.UnilateralFrictionScatter

open Matrix TransferRigidMotion

set_option autoImplicit false

variable {K I : Type*}

abbrev Block (K : Type*) := Matrix (Fin 3) (Fin 3) K

/-- Normal compression and the squared circular friction inequality. -/
def InCone [Ring K] [LE K] (μ : K) (f : Vec3 K) : Prop :=
  0 ≤ f 0 ∧ (f 1)^2 + (f 2)^2 ≤ (μ * f 0)^2

private def tangent [Ring K] : Fin 4 → Fin 2 → K := ![![1,0], ![-1,0], ![0,1], ![0,-1]]

/-- Unit normal and one tangential load of magnitude `μ`. The first pair uses
the positive and negative first tangent, the second pair the second tangent. -/
def cardinalLoad [Ring K] (μ : K) (j : Fin 4) : Vec3 K :=
  ![1, μ * tangent j 0, μ * tangent j 1]

/-- The sum of the blocks returns the original force in every coordinate. -/
def ConservesResultant [Semiring K] [Fintype I] (A : I → Block K) : Prop := ∑ i, A i = 1

theorem conservesResultant_iff [Semiring K] [Fintype I] (A : I → Block K) :
    ConservesResultant A ↔ ∀ f, ∑ i, A i *ᵥ f = f := by
  constructor
  · intro h f
    rw [← sum_mulVec, h, one_mulVec]
  · intro h
    apply ext_of_mulVec_single
    intro j
    rw [sum_mulVec, h, one_mulVec]

/-- Every source accepts the four target boundary loads. -/
def PassesCardinals [Ring K] [LE K] (μ : K) (A : I → Block K) : Prop :=
  ∀ i j, InCone μ (A i *ᵥ cardinalLoad μ j)

def PreservesCone [Ring K] [LE K] (μ : K) (A : I → Block K) : Prop :=
  ∀ i f, InCone μ f → InCone μ (A i *ᵥ f)

/-- Point-force torque about one common Cartesian origin. -/
def PreservesTorque [CommRing K] [LE K] [Fintype I] (μ : K) (p : I → Vec3 K) (q o : Vec3 K)
    (A : I → Block K) : Prop :=
  ∀ f, InCone μ f → ∑ i, cross (p i - o) (A i *ᵥ f) = cross (q - o) f

section Ordered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem cardinal_mem (μ : K) (j : Fin 4) : InCone μ (cardinalLoad μ j) := by
  fin_cases j <;> simp [InCone, cardinalLoad, tangent, Matrix.cons_val_two]

/-- Each summand of a boundary force lies on the same ray. The squared
tangent components along and across the ray add to the squared tangent norm. -/
private theorem on_boundary_ray [Fintype I] (μ : K) (hμ : 0 < μ) (r s : K) (unit : r^2 + s^2 = 1)
    (v : I → Vec3 K) (total : ∑ i, v i = ![1, μ*r, μ*s]) (valid : ∀ i, InCone μ (v i)) :
    ∀ i, v i = v i 0 • ![1, μ*r, μ*s] := by
  have bound (i : I) : (r*v i 1 + s*v i 2)^2 + (r*v i 2 - s*v i 1)^2 ≤ (μ*v i 0)^2 := calc
    _ = (r^2 + s^2)*((v i 1)^2 + (v i 2)^2) := by ring
    _ ≤ _ := by rw [unit, one_mul]; exact (valid i).2
  have nonnegative (i : I) : 0 ≤ μ*v i 0 - (r*v i 1 + s*v i 2) := by
    by_contra! h
    have beyond : μ*v i 0 < r*v i 1 + s*v i 2 := by linarith
    have positive : 0 < (r*v i 1 + s*v i 2) + μ*v i 0 := by
      linarith only [beyond, mul_nonneg hμ.le (valid i).1]
    nlinarith only [mul_pos (sub_pos.mpr beyond) positive, bound i, sq_nonneg (r*v i 2-s*v i 1)]
  have coordinate (k : Fin 3) : ∑ i, v i k = (![1, μ*r, μ*s] : Vec3 K) k := by
    simpa using congrFun total k
  have zero : ∑ i, (μ*v i 0 - (r*v i 1 + s*v i 2)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, coordinate 0, coordinate 1, coordinate 2]
    change μ*1 - (r*(μ*r) + s*(μ*s)) = 0
    linear_combination -μ*unit
  intro i
  have atBound := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonnegative j)).mp zero i (Finset.mem_univ i)
  have parallel := (sub_eq_zero.mp atBound).symm
  have h := bound i
  rw [parallel] at h
  have perpendicular : r*v i 2 - s*v i 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have x : v i 1 = v i 0 * (μ*r) := by linear_combination -(v i 1)*unit + r*parallel - s*perpendicular
  have y : v i 2 = v i 0 * (μ*s) := by linear_combination -(v i 2)*unit + s*parallel + r*perpendicular
  funext k
  fin_cases k <;> simp [x, y]

/-- Linearity couples the four possibly different boundary shares. The two
opposite pairs have the same sum, and three of the probes span force space. -/
private theorem scalar_of_cardinal_rays (μ : K) (hμ : 0 < μ) (T : Block K)
    (onRay : ∀ j, T *ᵥ cardinalLoad μ j = (T *ᵥ cardinalLoad μ j) 0 • cardinalLoad μ j) :
    T = (T *ᵥ cardinalLoad μ 0) 0 • (1 : Block K) := by
  let w (j : Fin 4) := (T *ᵥ cardinalLoad μ j) 0
  have paired : cardinalLoad μ 0 + cardinalLoad μ 1 = cardinalLoad μ 2 + cardinalLoad μ 3 := by
    funext k
    fin_cases k <;> simp [cardinalLoad, tangent, Matrix.cons_val_two]
  have balance : w 0 • cardinalLoad μ 0 + w 1 • cardinalLoad μ 1 =
      w 2 • cardinalLoad μ 2 + w 3 • cardinalLoad μ 3 := calc
    _ = T *ᵥ cardinalLoad μ 0 + T *ᵥ cardinalLoad μ 1 := congrArg₂ (· + ·) (onRay 0).symm (onRay 1).symm
    _ = T *ᵥ cardinalLoad μ 2 + T *ᵥ cardinalLoad μ 3 := by rw [← mulVec_add, paired, mulVec_add]
    _ = _ := congrArg₂ (· + ·) (onRay 2) (onRay 3)
  have normal := congrFun balance 0
  have first := congrFun balance 1
  have second := congrFun balance 2
  simp [cardinalLoad, tangent, Matrix.cons_val_two] at normal first second
  have firstPair : w 0 = w 1 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (w 0 - w 1)*μ = 0 by linear_combination first)).resolve_right hμ.ne'
  have secondPair : w 2 = w 3 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (w 2 - w 3)*μ = 0 by linear_combination -second)).resolve_right hμ.ne'
  have common (j : Fin 4) : w j = w 0 := by
    have across : w 2 = w 0 := by linarith only [normal, firstPair, secondPair]
    fin_cases j
    · rfl
    · exact firstPair.symm
    · exact across
    · exact secondPair.symm.trans across
  let D := T - w 0 • (1 : Block K)
  have vanishes (j : Fin 4) : D *ᵥ cardinalLoad μ j = 0 := by
    change (T - w 0 • (1 : Block K)) *ᵥ _ = _
    rw [sub_mulVec, smul_mulVec, one_mulVec, onRay j, show (T *ᵥ cardinalLoad μ j) 0 = w 0 from common j, sub_self]
  apply sub_eq_zero.mp
  change D = 0
  ext i k
  have plus := congrFun (vanishes 0) i
  have minus := congrFun (vanishes 1) i
  have other := congrFun (vanishes 2) i
  simp [mulVec, dotProduct, Fin.sum_univ_three, cardinalLoad, tangent, Matrix.cons_val_two] at plus minus other
  have zeroNormal : D i 0 = 0 := by linarith only [plus, minus]
  have zeroFirst : D i 1 = 0 :=
    (mul_eq_zero.mp (show D i 1*μ = 0 by linear_combination plus - zeroNormal)).resolve_right hμ.ne'
  have zeroSecond : D i 2 = 0 :=
    (mul_eq_zero.mp (show D i 2*μ = 0 by linear_combination other - zeroNormal)).resolve_right hμ.ne'
  fin_cases k
  · exact zeroNormal
  · exact zeroFirst
  · exact zeroSecond

private theorem cone_smul {μ a : K} {f : Vec3 K} (ha : 0 ≤ a) (hf : InCone μ f) :
    InCone μ (a • f) := by
  refine ⟨mul_nonneg ha hf.1, ?_⟩
  change (a*f 1)^2 + (a*f 2)^2 ≤ (μ*(a*f 0))^2
  nlinarith only [mul_le_mul_of_nonneg_left hf.2 (sq_nonneg a)]

variable [Fintype I]

/-- Exact force conservation and four admitted cardinal loads characterize
nonnegative scalar shares of the identity summing to one. -/
theorem force_and_cardinals_iff_shares (μ : K) (hμ : 0 < μ) (A : I → Block K) :
    ConservesResultant A ∧ PassesCardinals μ A ↔
      ∃ w : I → K, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i, A i = w i • (1 : Block K) := by
  constructor
  · rintro ⟨conserves, test⟩
    have force := (conservesResultant_iff A).mp conserves
    have unit (j : Fin 4) : (tangent j 0 : K)^2 + (tangent j 1)^2 = 1 := by fin_cases j <;> norm_num [tangent]
    have onRay (i j) : A i *ᵥ cardinalLoad μ j = (A i *ᵥ cardinalLoad μ j) 0 • cardinalLoad μ j :=
      on_boundary_ray μ hμ (tangent j 0) (tangent j 1) (unit j) (fun k => A k *ᵥ cardinalLoad μ j)
        (force (cardinalLoad μ j)) (fun k => test k j) i
    refine ⟨fun i => (A i *ᵥ cardinalLoad μ 0) 0, fun i => (test i 0).1, ?_, fun i =>
      scalar_of_cardinal_rays μ hμ (A i) (onRay i)⟩
    simpa [cardinalLoad] using congrFun (force (cardinalLoad μ 0)) 0
  · rintro ⟨w, positive, total, blocks⟩
    constructor
    · unfold ConservesResultant
      simp only [blocks, ← Finset.sum_smul, total, one_smul]
    · intro i j
      rw [blocks, smul_mulVec, one_mulVec]
      exact cone_smul (positive i) (cardinal_mem μ j)

/-- Under exact resultant conservation the four probes decide admissibility
of every source for every load in the target cone. -/
theorem four_iff_all (μ : K) (hμ : 0 < μ) (A : I → Block K) (force : ConservesResultant A) :
    PassesCardinals μ A ↔ PreservesCone μ A := by
  constructor
  · intro test i f hf
    obtain ⟨w, positive, _, blocks⟩ := (force_and_cardinals_iff_shares μ hμ A).mp ⟨force, test⟩
    rw [blocks, smul_mulVec, one_mulVec]
    exact cone_smul (positive i) hf
  · intro all i j
    exact all i _ (cardinal_mem μ j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_torque (p : I → Vec3 K) (w : I → K) (f : Vec3 K) :
    (∑ i, cross (p i) (w i • f)) = cross (∑ i, w i • p i) f := by
  funext k
  fin_cases k <;> simp [cross, Matrix.cons_val, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_left_comm, mul_comm, mul_assoc]

private theorem point_eq_of_torques (μ : K) (hμ : 0 < μ) (p q : Vec3 K)
    (torques : ∀ f, InCone μ f → cross p f = cross q f) : p = q := by
  have normalLoad : InCone μ ![1,0,0] := by
    change (0 : K) ≤ 1 ∧ 0^2 + 0^2 ≤ (μ*1)^2
    simpa using sq_nonneg μ
  have normal := torques ![1,0,0] normalLoad
  have oblique := torques (cardinalLoad μ 0) (cardinal_mem μ 0)
  have second := congrFun normal 2
  have third := congrFun normal 1
  have mixed := congrFun oblique 2
  simp [cross, cardinalLoad, tangent, Matrix.cons_val_two] at second third mixed
  have first : p 0 = q 0 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (p 0 - q 0)*μ = 0 by linear_combination mixed + second)).resolve_right hμ.ne'
  funext k
  fin_cases k
  · exact first
  · exact second
  · exact third

/-- With total share one, torque preservation about any common origin is
equivalent to the target point being the weighted centroid of source points. -/
theorem torque_iff_centroid (μ : K) (hμ : 0 < μ) (p : I → Vec3 K) (q o : Vec3 K)
    (w : I → K) (total : ∑ i, w i = 1) :
    PreservesTorque μ p q o (fun i => w i • (1 : Block K)) ↔ ∑ i, w i • p i = q := by
  have shift : (∑ i, w i • (p i - o)) = (∑ i, w i • p i) - o := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, total, one_smul]
  simp only [PreservesTorque, smul_mulVec, one_mulVec, sum_torque, shift]
  constructor
  · intro torques
    exact sub_left_inj.mp (point_eq_of_torques μ hμ _ _ torques)
  · intro centroid _ _
    rw [centroid]

/-- A linear scatter preserving resultant, the common cone, and point torques
exists exactly when the target has nonnegative centroid weights in the field. -/
theorem exists_scatter_iff_centroid (μ : K) (hμ : 0 < μ) (p : I → Vec3 K) (q : Vec3 K) :
    (∃ A, ConservesResultant A ∧ PreservesCone μ A ∧ ∀ o, PreservesTorque μ p q o A) ↔
      ∃ w : I → K, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = q := by
  constructor
  · rintro ⟨A, force, admissible, moments⟩
    obtain ⟨w, positive, total, blocks⟩ := (force_and_cardinals_iff_shares μ hμ A).mp
      ⟨force, (four_iff_all μ hμ A force).mpr admissible⟩
    refine ⟨w, positive, total, (torque_iff_centroid μ hμ p q 0 w total).mp ?_⟩
    simpa only [← funext blocks] using moments 0
  · rintro ⟨w, positive, total, centroid⟩
    let A (i : I) := w i • (1 : Block K)
    have checks := (force_and_cardinals_iff_shares μ hμ A).mpr ⟨w, positive, total, fun _ => rfl⟩
    exact ⟨A, checks.1, (four_iff_all μ hμ A checks.1).mp checks.2,
      fun o => (torque_iff_centroid μ hμ p q o w total).mpr centroid⟩

end Ordered

namespace Controls

/-- The two source blocks share the normal equally and sum to the identity. -/
def widerBlocks : Fin 2 → Block ℚ :=
  let A := !![1/2, 0, 0; 0, 1/2, 3/4; 0, 3/4, 1/2]
  ![A, 1-A]

def oblique : Vec3 ℚ := ![1, 3/5, 4/5]

/-- A unit-friction target and two sources of friction two pass all four
cardinal tests. On a different unit-boundary load the first block exceeds
the source allowance by 213/400 in squared tangential magnitude. -/
theorem wider_sources_fail :
    ConservesResultant widerBlocks ∧
    (∀ i j, let f := widerBlocks i *ᵥ cardinalLoad 1 j
      InCone 2 f ∧ f 0 = 1/2 ∧ (f 1)^2 + (f 2)^2 = 13/16) ∧
    InCone 1 oblique ∧
    let f := widerBlocks 0 *ᵥ oblique
    let g := widerBlocks 1 *ᵥ oblique
    f = ![1/2, 9/10, 17/20] ∧ (f 1)^2 + (f 2)^2 = 613/400 ∧ (2*f 0)^2 = 1 ∧ ¬InCone 2 f ∧
    g = ![1/2, -3/10, -1/20] ∧ (g 1)^2 + (g 2)^2 = 37/400 ∧ InCone 2 g := by
  unfold ConservesResultant InCone
  decide +kernel

private def shares : Fin 2 → ℚ := ![1/3, 2/3]
private def blocks (i : Fin 2) : Block ℚ := shares i • (1 : Block ℚ)
private def sites : Fin 2 → Vec3 ℚ := ![![0,0,0], ![3,0,0]]
private def target : Vec3 ℚ := ![2,0,0]

/-- At common friction two the three-unit segment admits a scatter at its
two-unit point, including loads outside the unit-friction cone. -/
theorem nonunit_chart :
    ConservesResultant blocks ∧ PassesCardinals 2 blocks ∧ PreservesCone 2 blocks ∧
    (∀ o, PreservesTorque 2 sites target o blocks) ∧
    InCone (2 : ℚ) ![1,6/5,8/5] ∧ ¬InCone (1 : ℚ) ![1,6/5,8/5] := by
  have force : ConservesResultant blocks := by unfold ConservesResultant; decide +kernel
  have four : PassesCardinals 2 blocks := by unfold PassesCardinals InCone; decide +kernel
  refine ⟨force, four, (four_iff_all 2 (by decide) blocks force).mp four, fun o =>
    (torque_iff_centroid 2 (by decide) sites target o shares (by decide +kernel)).mpr (by decide +kernel), ?_⟩
  unfold InCone
  decide +kernel

private def normalContact (n : ℚ) : UnilateralWrenchTransfer.ContactRay :=
  UnilateralWrenchTransfer.ContactRay.atPoint ![1,0,0] (by decide +kernel) ![n,0,0]

/-- Displacing a point along this normal preserves its registered ray wrench.
A cardinal tangential component reads a unit change in the third moment. -/
theorem normal_ray_misses_oblique_torque :
    (normalContact 0).wrench 0 = (normalContact 1).wrench 0 ∧
    InCone (1 : ℚ) ![1,1,0] ∧ cross (normalContact 0).position ![1,1,0] = 0 ∧
    cross (normalContact 1).position ![1,1,0] = ![0,0,1] := by
  unfold InCone
  decide +kernel

end Controls

end Max.UnilateralFrictionScatter

/-- info: 'Max.UnilateralFrictionScatter.conservesResultant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.conservesResultant_iff

/-- info: 'Max.UnilateralFrictionScatter.force_and_cardinals_iff_shares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.force_and_cardinals_iff_shares

/-- info: 'Max.UnilateralFrictionScatter.four_iff_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.four_iff_all

/-- info: 'Max.UnilateralFrictionScatter.torque_iff_centroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.torque_iff_centroid

/-- info: 'Max.UnilateralFrictionScatter.exists_scatter_iff_centroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.exists_scatter_iff_centroid

/-- info: 'Max.UnilateralFrictionScatter.Controls.wider_sources_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.Controls.wider_sources_fail

/-- info: 'Max.UnilateralFrictionScatter.Controls.nonunit_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.Controls.nonunit_chart

/-- info: 'Max.UnilateralFrictionScatter.Controls.normal_ray_misses_oblique_torque' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionScatter.Controls.normal_ray_misses_oblique_torque
