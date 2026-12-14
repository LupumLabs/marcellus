import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Tactic.FieldSimp

/-! # An affine test for exceptional Coulomb equilibria

Fix an exceptional equilibrium x. Invert the sites about x. Every common
center of the inverted sites inverts back to an exceptional equilibrium.
This exhausts the other exceptional equilibria if deleting one site
leaves an affinely independent family.
-/

namespace Max.Hypotheses.Electrostatics

open EuclideanGeometry AffineSubspace

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y z : V}

/-- All centers, including those outside the affine span. -/
def Center (p : ι → V) (z : V) : Prop :=
  ∀ i j, dist z (p i) = dist z (p j)

theorem Center.line {u v : V} (hu : Center p u) (hv : Center p v) (t : ℝ) :
    Center p (AffineMap.lineMap u v t) := by
  intro i j
  exact mem_perpBisector_iff_dist_eq.mp (AffineMap.lineMap_mem t
    (mem_perpBisector_iff_dist_eq.mpr (hu i j)) (mem_perpBisector_iff_dist_eq.mpr (hv i j)))

omit [InnerProductSpace ℝ V] in
theorem Center.away [Nontrivial ι] (hz : Center p z)
    (hp : Function.Injective p) (i : ι) : z ≠ p i := by
  obtain ⟨j, hj⟩ := exists_ne i
  rintro rfl
  exact hj (hp (dist_eq_zero.mp ((hz j i).trans (dist_self _))).symm)

theorem inverted_center_iff (away : ∀ i, x ≠ p i) (hy : y ≠ x) :
    Center (inversion x 1 ∘ p) (inversion x 1 y) ↔
      ∀ i j, dist y (p i) / dist x (p i) = dist y (p j) / dist x (p j) := by
  have formula (i : ι) :
      dist (inversion x 1 y) (inversion x 1 (p i)) =
        (dist y (p i) / dist x (p i)) / dist y x := by
    rw [dist_inversion_inversion hy (away i).symm, dist_comm (p i) x,
      one_pow, one_div, inv_mul_eq_div, mul_comm (dist y x), div_div]
  simp only [Center, Function.comp_apply, formula, div_left_inj' (dist_ne_zero.mpr hy)]

variable [Fintype ι]

/-- Proportional distances preserve both homogeneous equations. -/
theorem Exceptional.of_ratio [Nonempty ι] (hx : Exceptional p q x)
    (away : ∀ i, y ≠ p i)
    (ratio : ∀ i j, dist y (p i) / dist x (p i) = dist y (p j) / dist x (p j)) :
    Exceptional p q y := by
  obtain ⟨ax, sum, moment⟩ := (exceptional_iff ..).mp hx
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  let c := ((dist y (p j) / dist x (p j)) ^ 3)⁻¹
  have scale (i : ι) : weight p q y i = c * weight p q x i := by
    unfold c weight
    rw [← ratio i j]
    have dx := dist_ne_zero.mpr (ax i)
    have dy := dist_ne_zero.mpr (away i)
    field_simp
  refine (exceptional_iff p q y).mpr ⟨away, ?_, ?_⟩
  · simp only [scale, ← Finset.mul_sum, sum, mul_zero]
  · simp only [scale, mul_smul, ← Finset.smul_sum, moment, smul_zero]

/-- The reverse construction does not need a rank condition on the sites. -/
theorem Exceptional.of_center [Nontrivial ι] (hx : Exceptional p q x)
    (hp : Function.Injective p) (hz : Center (inversion x 1 ∘ p) z) :
    Exceptional p q (inversion x 1 z) := by
  by_cases h : z = x
  · simpa [h] using hx
  let y := inversion x 1 z
  have hy : y ≠ x := (inversion_eq_center one_ne_zero).not.mpr h
  have away (i : ι) : y ≠ p i := by
    intro he
    apply hz.away ((inversion_injective x one_ne_zero).comp hp) i
    change z = inversion x 1 (p i)
    rw [← he, show y = inversion x 1 z from rfl, inversion_inversion x one_ne_zero]
  apply hx.of_ratio away
  apply (inverted_center_iff hx.1.1 hy).mp
  rwa [show y = inversion x 1 z from rfl, inversion_inversion x one_ne_zero]

private theorem restrictSum {M : Type*} [AddCommMonoid M] {a : ι} [DecidableEq ι]
    (f : ι → M) (hf : f a = 0) : ∑ j : {j // j ≠ a}, f j = ∑ j, f j := by
  rw [← Finset.sum_subtype (Finset.univ.erase a) (by simp),
    ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ a), hf, add_zero]

private theorem Relation.zero_of_delete {w : ι → ℝ} (hw : Relation p w)
    {a : ι} (ind : AffineIndependent ℝ (fun i : {i // i ≠ a} => p i))
    (ha : w a = 0) (i : ι) : w i = 0 := by
  classical
  by_cases h : i = a
  · exact h ▸ ha
  have hs := (restrictSum w ha).trans hw.1
  apply (affineIndependent_iff_of_fintype ..).mp ind (fun j => w j) hs _ ⟨i, h⟩
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : V),
    Finset.weightedVSubOfPoint_apply]
  simp only [vsub_eq_sub, sub_zero]
  exact (restrictSum (fun j => w j • p j) (by rw [ha, zero_smul])).trans hw.2

theorem Relation.proportional {u v : ι → ℝ} (hu : Relation p u) (hv : Relation p v)
    {a : ι} (ind : AffineIndependent ℝ (fun i : {i // i ≠ a} => p i)) (ha : u a ≠ 0) :
    ∃ c : ℝ, ∀ i, v i = c * u i := by
  let c := v a / u a
  have hd : Relation p (fun i => v i - c * u i) := by
    constructor
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu.1, hv.1, mul_zero, sub_zero]
    · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hu.2, hv.2, smul_zero, sub_zero]
  exact ⟨c, fun i => sub_eq_zero.mp (hd.zero_of_delete ind
    (sub_eq_zero.mpr (div_mul_cancel₀ _ ha).symm) i)⟩

/-- Only the forward implication needs uniqueness of the affine relation. -/
theorem Exceptional.iff_center [Nontrivial ι] (hx : Exceptional p q x)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {a : ι} (ind : AffineIndependent ℝ (fun i : {i // i ≠ a} => p i)) (hy : y ≠ x) :
    Exceptional p q y ↔ Center (inversion x 1 ∘ p) (inversion x 1 y) := by
  constructor
  · intro he
    obtain ⟨ax, rx⟩ := (exceptional_iff ..).mp hx
    obtain ⟨ay, ry⟩ := (exceptional_iff ..).mp he
    have nz (i : ι) : weight p q x i ≠ 0 :=
      div_ne_zero (hq i) (pow_ne_zero _ (dist_ne_zero.mpr (ax i)))
    obtain ⟨c, hc⟩ := rx.proportional ry ind (nz a)
    have ratio (i : ι) : (dist y (p i) / dist x (p i)) ^ 3 = c⁻¹ := by
      have dx := dist_ne_zero.mpr (ax i)
      have dy := dist_ne_zero.mpr (ay i)
      have h := (div_eq_iff (nz i)).mpr (hc i)
      rw [← h]
      unfold weight
      have hi := hq i
      field_simp
    rw [inverted_center_iff ax hy]
    intro i j
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
      ((ratio i).trans (ratio j).symm)
  · intro hz
    simpa only [inversion_inversion x one_ne_zero] using hx.of_center hp hz

/-- Two distinct centers give a line of centers. Inversion may pass through x,
which is itself an equilibrium, so no puncture is needed in the range proof. -/
theorem Exceptional.infinite_of_three [Nontrivial ι] (hx : Exceptional p q x)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {a : ι} (ind : AffineIndependent ℝ (fun i : {i // i ≠ a} => p i))
    (hy : Exceptional p q y) (hz : Exceptional p q z)
    (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z) :
    Set.Infinite {u | Exceptional p q u} := by
  have cy := (hx.iff_center hp hq ind hyx).mp hy
  have cz := (hx.iff_center hp hq ind hzx).mp hz
  have inj := inversion_injective x (one_ne_zero : (1 : ℝ) ≠ 0)
  apply (Set.infinite_range_of_injective
    (inj.comp (AffineMap.lineMap_injective ℝ (inj.ne hyz)))).mono
  rintro _ ⟨t, rfl⟩
  exact hx.of_center hp (cy.line cz t)

end Max.Hypotheses.Electrostatics
