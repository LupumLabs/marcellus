import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Barycentric coefficients for a single affine cut of a finite generating family. -/

namespace Navier.IntervalPriorContrast.ChordCut

open scoped BigOperators

variable {R ι : Type*} [Field R]

/-- The coordinate of a chord intersection, oriented from positive to negative tag. -/
def crossing (tag value : ι → R) (i j : ι) : R :=
  ((-(tag j)) * value i + tag i * value j) / (tag i - tag j)

section Coefficients

variable [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

/-- A nonpositive weighted tag admits one set of nonnegative coefficients for every
coordinate. Equality eliminates the coefficients of strictly negative original points. -/
theorem exists_cut_weights (weight tag : ι → R) (nonnegative : ∀ i, 0 ≤ weight i)
    (feasible : ∑ i, weight i * tag i ≤ 0) :
    ∃ (keep : ι → R) (chord : ι → ι → R),
      (∀ i, 0 ≤ keep i) ∧ (∀ i j, 0 ≤ chord i j) ∧
      (∀ i, keep i ≠ 0 → tag i ≤ 0) ∧
      ((∑ i, weight i * tag i = 0) → ∀ i, keep i ≠ 0 → tag i = 0) ∧
      (∀ i j, chord i j ≠ 0 → 0 < tag i ∧ tag j < 0) ∧
      (∀ value : ι → R, (∑ i, weight i * value i) =
        (∑ i, keep i * value i) + ∑ i, ∑ j, chord i j * crossing tag value i j) := by
  let above : ι → R := fun i => if 0 < tag i then weight i else 0
  let below : ι → R := fun i => if tag i < 0 then weight i else 0
  let level : ι → R := fun i => if tag i = 0 then weight i else 0
  let positiveMass : R := ∑ i, above i * tag i
  let negativeMass : R := ∑ i, below i * (-tag i)
  let keep : ι → R := fun i => level i + below i * (1 - positiveMass / negativeMass)
  let chord : ι → ι → R :=
    fun i j => above i * below j * (tag i - tag j) / negativeMass
  have below_nonnegative (i : ι) : 0 ≤ below i := by
    dsimp [below]
    split <;> first | exact nonnegative i | exact le_rfl
  have negative_term_nonnegative (i : ι) : 0 ≤ below i * (-tag i) := by
    dsimp [below]
    split
    · exact mul_nonneg (nonnegative i) (neg_nonneg.mpr (le_of_lt ‹tag i < 0›))
    · rw [zero_mul]
  have positive_term_nonnegative (i : ι) : 0 ≤ above i * tag i := by
    dsimp [above]
    split
    · exact mul_nonneg (nonnegative i) (le_of_lt ‹0 < tag i›)
    · rw [zero_mul]
  have negative_nonnegative : 0 ≤ negativeMass :=
    Finset.sum_nonneg fun i _ => negative_term_nonnegative i
  have positive_nonnegative : 0 ≤ positiveMass :=
    Finset.sum_nonneg fun i _ => positive_term_nonnegative i
  have mass_balance : positiveMass - negativeMass = ∑ i, weight i * tag i := by
    rw [show positiveMass - negativeMass =
      ∑ i, (above i * tag i - below i * (-tag i)) by
        simp only [positiveMass, negativeMass, Finset.sum_sub_distrib]]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (tag i) 0 with neg | zero | pos
    · simp [above, below, neg, not_lt.mpr neg.le]
    · simp [zero]
    · simp [above, below, pos, not_lt.mpr pos.le]
  have mass_order : positiveMass ≤ negativeMass := sub_nonpos.mp (mass_balance ▸ feasible)
  have fraction_le_one : positiveMass / negativeMass ≤ 1 := by
    rcases negative_nonnegative.eq_or_lt with zero | positive
    · simp [← zero]
    · rw [div_le_iff₀ positive, one_mul]
      exact mass_order
  have weight_split (i : ι) : weight i = above i + below i + level i := by
    rcases lt_trichotomy (tag i) 0 with neg | zero | pos
    · simp [above, below, level, neg, neg.ne, not_lt.mpr neg.le]
    · simp [above, below, level, zero]
    · simp [above, below, level, pos, pos.ne', not_lt.mpr pos.le]
  have below_zero_of_mass_zero (zero : negativeMass = 0) (i : ι) : below i = 0 := by
    have term_zero : below i * (-tag i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => negative_term_nonnegative j).mp
        zero i (Finset.mem_univ i)
    by_cases neg : tag i < 0
    · exact (mul_eq_zero.mp term_zero).resolve_right (neg_ne_zero.mpr neg.ne)
    · simp [below, neg]
  have above_zero_of_mass_zero (zero : positiveMass = 0) (i : ι) : above i = 0 := by
    have term_zero : above i * tag i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => positive_term_nonnegative j).mp
        zero i (Finset.mem_univ i)
    by_cases pos : 0 < tag i
    · exact (mul_eq_zero.mp term_zero).resolve_right pos.ne'
    · simp [above, pos]
  refine ⟨keep, chord, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hlevel : 0 ≤ level i := by
      dsimp [level]
      split <;> first | exact nonnegative i | exact le_rfl
    exact add_nonneg hlevel (mul_nonneg (below_nonnegative i) (sub_nonneg.mpr fraction_le_one))
  · intro i j
    by_cases pos : 0 < tag i
    · by_cases neg : tag j < 0
      · exact div_nonneg
          (mul_nonneg (mul_nonneg (by simpa [above, pos] using nonnegative i)
            (below_nonnegative j)) (sub_nonneg.mpr (neg.trans pos).le)) negative_nonnegative
      · simp [chord, below, neg]
    · simp [chord, above, pos]
  · intro i hkeep
    apply le_of_not_gt
    intro pos
    exact hkeep (by simp [keep, level, below, pos.ne', not_lt.mpr pos.le])
  · intro onSection i hkeep
    have masses_equal : positiveMass = negativeMass :=
      sub_eq_zero.mp (mass_balance.trans onSection)
    have only_level : keep i = level i := by
      by_cases zero : negativeMass = 0
      · simp [keep, below_zero_of_mass_zero zero i]
      · simp [keep, masses_equal, zero]
    by_contra nonzero
    exact hkeep (by simp [only_level, level, nonzero])
  · intro i j hchord
    constructor
    · by_contra not_pos
      exact hchord (by simp [chord, above, not_pos])
    · by_contra not_neg
      exact hchord (by simp [chord, below, not_neg])
  · intro value
    by_cases zero : negativeMass = 0
    · have plus_zero : positiveMass = 0 :=
        le_antisymm (mass_order.trans_eq zero) positive_nonnegative
      have habove := above_zero_of_mass_zero plus_zero
      have hbelow := below_zero_of_mass_zero zero
      simpa [keep, chord, habove, hbelow] using
        (Finset.sum_congr rfl fun i _ => congrArg (· * value i) (weight_split i))
    · have pair_formula (i j : ι) :
          chord i j * crossing tag value i j =
            (above i * value i) * (below j * (-tag j) / negativeMass) +
            (above i * tag i / negativeMass) * (below j * value j) := by
        by_cases pos : 0 < tag i
        · by_cases neg : tag j < 0
          · have sep : tag i - tag j ≠ 0 := sub_ne_zero.mpr (neg.trans pos).ne'
            dsimp only [chord, crossing]
            field_simp [zero, sep]
          · simp [chord, below, neg]
        · simp [chord, above, pos]
      have chord_sum : (∑ i, ∑ j, chord i j * crossing tag value i j) =
          (∑ i, above i * value i) + (positiveMass / negativeMass) * ∑ j, below j * value j := by
        simp only [pair_formula, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.sum_div]
        change (∑ i, above i * value i) * (negativeMass / negativeMass) +
          (positiveMass / negativeMass) * (∑ j, below j * value j) = _
        rw [div_self zero, mul_one]
      have keep_sum : (∑ i, keep i * value i) =
          (∑ i, level i * value i) + (1 - positiveMass / negativeMass) * ∑ i, below i * value i := by
        simp only [keep, add_mul, Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      calc
        (∑ i, weight i * value i) = (∑ i, (above i + below i + level i) * value i) :=
          Finset.sum_congr rfl fun i _ => congrArg (· * value i) (weight_split i)
        _ = _ := by
          rw [chord_sum, keep_sum]
          simp only [add_mul, Finset.sum_add_distrib]
          ring

/-- Nonnegativity on the zero-tag generators controls every weighted point of the section. -/
theorem nonnegative_of_section (weight tag value : ι → R)
    (nonnegative : ∀ i, 0 ≤ weight i) (onSection : ∑ i, weight i * tag i = 0)
    (boundary : ∀ i, tag i = 0 → 0 ≤ value i)
    (crosses : ∀ i j, 0 < tag i → tag j < 0 → 0 ≤ crossing tag value i j) :
    0 ≤ ∑ i, weight i * value i := by
  obtain ⟨keep, chord, keep_nonnegative, chord_nonnegative, _, keep_boundary,
    chord_crosses, reconstruct⟩ := exists_cut_weights weight tag nonnegative onSection.le
  rw [reconstruct value]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    by_cases zero : keep i = 0
    · simp [zero]
    · exact mul_nonneg (keep_nonnegative i) (boundary i (keep_boundary onSection i zero))
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases zero : chord i j = 0
    · simp [zero]
    · obtain ⟨pos, neg⟩ := chord_crosses i j zero
      exact mul_nonneg (chord_nonnegative i j) (crosses i j pos neg)

end Coefficients

section Hull

variable {κ : Type*} [LinearOrder R]

/-- Apply the same chord coefficients to each coordinate, including original-law atoms. -/
def crossingLift (tag : ι → R) (point : ι → κ → R) (i j : ι) : κ → R :=
  fun k => crossing tag (fun a => point a k) i j

private theorem crossingLift_eq_lineMap (tag : ι → R) (point : ι → κ → R) {i j : ι}
    (pos : 0 < tag i) (neg : tag j < 0) :
    crossingLift tag point i j =
      AffineMap.lineMap (point i) (point j) (tag i / (tag i - tag j)) := by
  have sep : tag i - tag j ≠ 0 := sub_ne_zero.mpr (neg.trans pos).ne'
  funext k
  rw [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_ring]
  simp only [crossingLift, crossing]
  field_simp [sep]
  ring

/-- An affine readout of the lifted law uses the same chord parameter as the law itself. -/
theorem map_crossingLift {E : Type*} [AddCommGroup E] [Module R E]
    (f : (κ → R) →ᵃ[R] E) (tag : ι → R) (point : ι → κ → R) {i j : ι}
    (pos : 0 < tag i) (neg : tag j < 0) :
    f (crossingLift tag point i j) =
      AffineMap.lineMap (f (point i)) (f (point j)) (tag i / (tag i - tag j)) := by
  rw [crossingLift_eq_lineMap tag point pos neg, f.apply_lineMap]

/-- Every strict crossing lift satisfies the original affine cut with equality. -/
theorem cut_crossingLift_zero (cut : (κ → R) →ᵃ[R] R) (point : ι → κ → R) {i j : ι}
    (pos : 0 < cut (point i)) (neg : cut (point j) < 0) :
    cut (crossingLift (cut ∘ point) point i j) = 0 := by
  rw [map_crossingLift cut (cut ∘ point) point pos neg, AffineMap.lineMap_apply_ring]
  simp only [Function.comp_apply]
  have sep : cut (point i) - cut (point j) ≠ 0 := sub_ne_zero.mpr (neg.trans pos).ne'
  field_simp [sep]
  ring

/-- Keep original generators with an allowed tag and all strictly crossing chord lifts. -/
def cutGenerators (allowed : Set R) (cut : (κ → R) →ᵃ[R] R) (point : ι → κ → R) :
    Set (κ → R) :=
  {x | ∃ i, cut (point i) ∈ allowed ∧ x = point i} ∪
    {x | ∃ i j, 0 < cut (point i) ∧ cut (point j) < 0 ∧
      x = crossingLift (cut ∘ point) point i j}

/-- When the hyperplane contains the whole family, every original point is retained. -/
theorem cutGenerators_eq_range_of_all_zero (allowed : Set R) (cut : (κ → R) →ᵃ[R] R)
    (point : ι → κ → R) (zero_allowed : (0 : R) ∈ allowed)
    (all_zero : ∀ i, cut (point i) = 0) :
    cutGenerators allowed cut point = Set.range point := by
  ext x
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, pos, _, _⟩)
    · exact ⟨i, rfl⟩
    · exact (lt_irrefl (0 : R) (all_zero i ▸ pos)).elim
  · rintro ⟨i, rfl⟩
    exact Or.inl ⟨i, by rwa [all_zero i], rfl⟩

/-- If every original tag is positive, there are no cut generators for a nonpositive cut. -/
theorem cutGenerators_eq_empty_of_all_positive (allowed : Set R) (cut : (κ → R) →ᵃ[R] R)
    (point : ι → κ → R) (nonpositive : allowed ⊆ Set.Iic 0)
    (all_positive : ∀ i, 0 < cut (point i)) :
    cutGenerators allowed cut point = ∅ := by
  ext x
  constructor
  · rintro (⟨i, inside, _⟩ | ⟨_, j, _, neg, _⟩)
    · exact (not_lt_of_ge (nonpositive inside) (all_positive i)).elim
    · exact (lt_asymm (all_positive j) neg).elim
  · exact False.elim

variable [IsStrictOrderedRing R]

/-- A crossing lift remains in any convex set containing its two original laws. -/
theorem crossingLift_mem (tag : ι → R) (point : ι → κ → R) {i j : ι}
    {laws : Set (κ → R)} (convex : Convex R laws) (hi : point i ∈ laws) (hj : point j ∈ laws)
    (pos : 0 < tag i) (neg : tag j < 0) :
    crossingLift tag point i j ∈ laws := by
  have sep : 0 < tag i - tag j := sub_pos.mpr (neg.trans pos)
  rw [crossingLift_eq_lineMap tag point pos neg]
  refine convex.lineMap_mem hi hj ⟨div_nonneg pos.le sep.le, ?_⟩
  rw [div_le_iff₀ sep, one_mul]
  simpa using sub_le_sub_left neg.le (tag i)

/-- A crossing in the image of stored laws has a feasible law lift with that exact readout. -/
theorem crossing_has_source_law {η : Type*} (readout : (κ → R) →ᵃ[R] (η → R))
    (cut : (η → R) →ᵃ[R] R) (law : ι → κ → R) {source : Set (κ → R)}
    (convex : Convex R source) {i j : ι} (hi : law i ∈ source) (hj : law j ∈ source)
    (pos : 0 < cut (readout (law i))) (neg : cut (readout (law j)) < 0) :
    ∃ lift ∈ source,
      readout lift = crossingLift (cut ∘ readout ∘ law) (readout ∘ law) i j ∧
        cut (readout lift) = 0 := by
  let image := readout ∘ law
  let tag := cut ∘ image
  let lift := crossingLift tag law i j
  have image_lift : readout lift = crossingLift tag image i j := by
    change readout (crossingLift tag law i j) = crossingLift tag image i j
    rw [map_crossingLift readout tag law pos neg, crossingLift_eq_lineMap tag image pos neg]
    rfl
  refine ⟨lift, crossingLift_mem tag law convex hi hj pos neg, image_lift, ?_⟩
  rw [image_lift]
  exact cut_crossingLift_zero cut image pos neg

variable [Fintype ι]

private theorem convexHull_cut (allowed : Set R) (cut : (κ → R) →ᵃ[R] R)
    (point : ι → κ → R) (allowed_cut : allowed = Set.Iic 0 ∨ allowed = {0}) :
    convexHull R (cutGenerators allowed cut point) =
      convexHull R (Set.range point) ∩ cut ⁻¹' allowed := by
  classical
  let tag := cut ∘ point
  have allowed_convex : Convex R allowed := by
    rcases allowed_cut with h | h
    · rw [h]
      exact convex_Iic 0
    · rw [h]
      exact convex_singleton 0
  have zero_allowed : (0 : R) ∈ allowed := by
    rcases allowed_cut with h | h <;> simp [h]
  refine Set.Subset.antisymm (convexHull_min ?_
    ((convex_convexHull R _).inter (allowed_convex.affine_preimage cut))) ?_
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, j, pos, neg, rfl⟩)
    · exact ⟨subset_convexHull R _ ⟨i, rfl⟩, hi⟩
    · refine ⟨crossingLift_mem tag point (convex_convexHull R _) (subset_convexHull R _ ⟨i, rfl⟩)
        (subset_convexHull R _ ⟨j, rfl⟩) pos neg, ?_⟩
      change cut (crossingLift tag point i j) ∈ allowed
      rwa [cut_crossingLift_zero cut point pos neg]
  · rintro x ⟨hull, cut_allowed⟩
    have hx_allowed : cut x ∈ allowed := cut_allowed
    rw [convexHull_range_eq_exists_affineCombination] at hull
    obtain ⟨active, w, w_nonnegative, w_total, x_formula⟩ := hull
    let weight : ι → R := fun i => if i ∈ active then w i else 0
    have weight_nonnegative (i : ι) : 0 ≤ weight i := by
      by_cases hi : i ∈ active <;> simp [weight, hi, w_nonnegative]
    have weight_total : ∑ i, weight i = 1 := by
      simpa [weight, ← Finset.sum_filter] using w_total
    have x_sum : x = ∑ i, weight i • point i := by
      rw [← x_formula, active.affineCombination_eq_linear_combination point w w_total]
      simp [weight, ite_smul]
    have tag_sum : ∑ i, weight i * tag i = cut x := by
      rw [← x_formula, active.map_affineCombination point w w_total cut,
        active.affineCombination_eq_linear_combination tag w w_total]
      simp [weight, ite_mul, smul_eq_mul]
    have feasible : ∑ i, weight i * tag i ≤ 0 := by
      rw [tag_sum]
      rcases allowed_cut with h | h
      · simpa [h] using hx_allowed
      · have hzero : cut x = 0 := by simpa [h] using hx_allowed
        exact hzero.le
    obtain ⟨keep, chord, keep_nonnegative, chord_nonnegative, keep_inside, keep_boundary,
      chord_crosses, reconstruct⟩ := exists_cut_weights weight tag weight_nonnegative feasible
    let mixWeight : ι ⊕ (ι × ι) → R
      | .inl i => keep i
      | .inr (i, j) => chord i j
    let mixPoint : ι ⊕ (ι × ι) → κ → R
      | .inl i => point i
      | .inr (i, j) => crossingLift tag point i j
    have mix_nonnegative (a : ι ⊕ (ι × ι)) : 0 ≤ mixWeight a := by
      rcases a with i | ⟨i, j⟩
      · exact keep_nonnegative i
      · exact chord_nonnegative i j
    have mix_total : ∑ a, mixWeight a = 1 := by
      have chord_mass (i j : ι) : chord i j * crossing tag (fun _ => 1) i j = chord i j := by
        by_cases h : chord i j = 0
        · simp [h]
        · obtain ⟨pos, neg⟩ := chord_crosses i j h
          have sep : tag i - tag j ≠ 0 := sub_ne_zero.mpr (neg.trans pos).ne'
          simp [crossing, show -tag j + tag i = tag i - tag j by ring, sep]
      have total := reconstruct (fun _ => 1)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simpa only [mixWeight, mul_one, chord_mass, weight_total] using total.symm
    have mix_membership (a : ι ⊕ (ι × ι)) (active : mixWeight a ≠ 0) :
        mixPoint a ∈ convexHull R (cutGenerators allowed cut point) := by
      apply subset_convexHull
      rcases a with i | ⟨i, j⟩
      · refine Or.inl ⟨i, ?_, rfl⟩
        rcases allowed_cut with h | h
        · rw [h]
          exact keep_inside i active
        · rw [h]
          have hzero : cut x = 0 := by simpa [h] using hx_allowed
          exact keep_boundary (tag_sum.trans hzero) i active
      · obtain ⟨pos, neg⟩ := chord_crosses i j active
        exact Or.inr ⟨i, j, pos, neg, rfl⟩
    have mix_reconstruction : x = ∑ a, mixWeight a • mixPoint a := by
      rw [x_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
      funext k
      simpa only [mixWeight, mixPoint, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, crossingLift] using reconstruct (fun i => point i k)
    rw [mix_reconstruction, ← finsum_eq_sum_of_fintype]
    exact (convex_convexHull R _).finsum_mem mix_nonnegative
      (by rwa [finsum_eq_sum_of_fintype]) mix_membership

/-- A halfspace retains every allowed original generator, including strictly slack ones. -/
theorem convexHull_nonpositive_cut (cut : (κ → R) →ᵃ[R] R) (point : ι → κ → R) :
    convexHull R (cutGenerators (Set.Iic 0) cut point) =
      convexHull R (Set.range point) ∩ cut ⁻¹' Set.Iic 0 :=
  convexHull_cut (Set.Iic 0) cut point (Or.inl rfl)

/-- The equality section retains the zero-tag originals and the strictly crossing chords. -/
theorem convexHull_zero_cut (cut : (κ → R) →ᵃ[R] R) (point : ι → κ → R) :
    convexHull R (cutGenerators {0} cut point) =
      convexHull R (Set.range point) ∩ cut ⁻¹' {0} :=
  convexHull_cut {0} cut point (Or.inr rfl)

end Hull

/-- Cutting the unit simplex by `u₁ + 4u₂ ≤ 1/2` creates the point `(0, 1/8)`.
The origin stays in the halfspace cut. The equality cut includes the crossing
and excludes the origin. The original points passing the cut cannot generate the crossing. -/
theorem fractional_cut_control :
    let point : Fin 3 → Fin 2 → ℚ := ![![0, 0], ![1, 0], ![0, 1]]
    let cut : (Fin 2 → ℚ) →ᵃ[ℚ] ℚ :=
      AffineMap.const ℚ (Fin 2 → ℚ) ((-1 : ℚ) / 2) +ᵥ
        ((LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) +
          (4 : ℚ) • LinearMap.proj (1 : Fin 2)).toAffineMap
    let witness : Fin 2 → ℚ := ![0, 1 / 8]
    witness ∈ convexHull ℚ (cutGenerators (Set.Iic 0) cut point) ∧
      witness ∈ convexHull ℚ (cutGenerators {0} cut point) ∧
      point 0 ∈ convexHull ℚ (cutGenerators (Set.Iic 0) cut point) ∧
      point 0 ∉ convexHull ℚ (cutGenerators {0} cut point) ∧
      witness ∉ convexHull ℚ {x | ∃ i, cut (point i) ≤ 0 ∧ x = point i} := by
  intro point cut witness
  have pos : 0 < cut (point 2) := by
    norm_num [cut, point, vadd_eq_add, Matrix.cons_val_two, Matrix.vecHead]
  have neg : cut (point 0) < 0 := by
    norm_num [cut, point, vadd_eq_add]
  have chord : witness = crossingLift (cut ∘ point) point 2 0 := by
    funext k
    fin_cases k <;> norm_num [witness, crossingLift, crossing, point, cut, vadd_eq_add,
      Matrix.cons_val_two, Matrix.vecHead]
  have old_only : {x | ∃ i, cut (point i) ≤ 0 ∧ x = point i} = {point 0} := by
    ext x
    constructor
    · rintro ⟨i, kept, eq⟩
      fin_cases i
      · exact eq
      · norm_num [point, cut, vadd_eq_add] at kept
      · norm_num [point, cut, vadd_eq_add] at kept
    · intro eq
      exact ⟨0, neg.le, eq⟩
  refine ⟨subset_convexHull ℚ _ (Or.inr ⟨2, 0, pos, neg, chord⟩),
    subset_convexHull ℚ _ (Or.inr ⟨2, 0, pos, neg, chord⟩),
    subset_convexHull ℚ _ (Or.inl ⟨0, neg.le, rfl⟩), ?_, ?_⟩
  · rw [convexHull_zero_cut]
    exact fun h => neg.ne h.2
  · rw [old_only, convexHull_singleton]
    intro h
    have hcoord := congrFun (Set.mem_singleton_iff.mp h) (1 : Fin 2)
    norm_num [witness, point] at hcoord

end Navier.IntervalPriorContrast.ChordCut

/-- info: 'Navier.IntervalPriorContrast.ChordCut.exists_cut_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.exists_cut_weights

/-- info: 'Navier.IntervalPriorContrast.ChordCut.nonnegative_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.nonnegative_of_section

/-- info: 'Navier.IntervalPriorContrast.ChordCut.crossingLift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.crossingLift_mem

/-- info: 'Navier.IntervalPriorContrast.ChordCut.map_crossingLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.map_crossingLift

/-- info: 'Navier.IntervalPriorContrast.ChordCut.cut_crossingLift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.cut_crossingLift_zero

/-- info: 'Navier.IntervalPriorContrast.ChordCut.crossing_has_source_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.crossing_has_source_law

/-- info: 'Navier.IntervalPriorContrast.ChordCut.convexHull_nonpositive_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.convexHull_nonpositive_cut

/-- info: 'Navier.IntervalPriorContrast.ChordCut.convexHull_zero_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.convexHull_zero_cut

/-- info: 'Navier.IntervalPriorContrast.ChordCut.fractional_cut_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.ChordCut.fractional_cut_control
