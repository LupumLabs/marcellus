import Max.BackwardEuler.BackwardEulerPointwiseMixture

/-! # Signs of quadratic separators on a coupled deadline domain

On each vertical slice a quadratic can attain its minimum at an endpoint or at
an interior vertex with positive leading coefficient. Checking those values gives
an exact weak-sign criterion for arbitrary real coefficient functions of the first
coordinate. A strict separator formed from the rows of one state refutes that
state's endpoint certificate.
-/

namespace Max.BackwardEulerCoupled

open Set Matrix
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

/-- Pairs of base coordinates obeying the product cutoff `q`. -/
def coupledBaseDomain (q : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ q ≤ p.1 * p.2}

theorem mem_coupledBaseDomain_iff_slice {q u v : ℝ} (hq : 0 < q) :
    (u, v) ∈ coupledBaseDomain q ↔ u ∈ Icc q 1 ∧ v ∈ Icc (q / u) 1 := by
  constructor
  · rintro ⟨hu, hv, hp⟩
    have qu : q ≤ u := hp.trans (by simpa using mul_le_mul_of_nonneg_left hv.2 hu.1)
    exact ⟨⟨qu, hu.2⟩, (div_le_iff₀ (hq.trans_le qu)).2 (by simpa only [mul_comm] using hp), hv.2⟩
  · rintro ⟨hu, hv⟩
    have pos := hq.trans_le hu.1
    exact ⟨⟨pos.le, hu.2⟩, ⟨(div_pos hq pos).le.trans hv.1, hv.2⟩,
      by simpa only [mul_comm] using (div_le_iff₀ pos).1 hv.1⟩

/-- Fiber polynomial with coefficients ordered by descending power. -/
def quadraticValue (a b c t : ℝ) : ℝ := a * t ^ 2 + b * t + c

/-- Weak sign on a closed interval. The vertex test is necessary only for a
positive leading coefficient and a vertex strictly between the endpoints. -/
theorem quadratic_nonneg_on_Icc_iff {a b c l r : ℝ} (hlr : l ≤ r) :
    (∀ t ∈ Icc l r, 0 ≤ quadraticValue a b c t) ↔
      0 ≤ quadraticValue a b c l ∧ 0 ≤ quadraticValue a b c r ∧
      (0 < a → -b / (2 * a) ∈ Ioo l r → 0 ≤ 4 * a * c - b ^ 2) := by
  let v := -b / (2 * a)
  have slope_zero (ha : 0 < a) : (2 * a) * v = -b :=
    mul_div_cancel₀ _ (by positivity : (2 * a) ≠ 0)
  have square (t : ℝ) : 4 * a * quadraticValue a b c t =
      (2 * a * t + b) ^ 2 + (4 * a * c - b ^ 2) := by unfold quadraticValue; ring
  have diff (s t : ℝ) : quadraticValue a b c t - quadraticValue a b c s =
      (t - s) * (a * (s + t) + b) := by unfold quadraticValue; ring
  constructor
  · intro sign
    refine ⟨sign l ⟨le_rfl, hlr⟩, sign r ⟨hlr, le_rfl⟩, ?_⟩
    intro ha hv
    have h := mul_nonneg (by positivity : 0 ≤ 4 * a) (sign v ⟨hv.1.le, hv.2.le⟩)
    simpa only [square, slope_zero ha, neg_add_cancel, zero_pow (by decide : 2 ≠ 0),
      zero_add] using h
  · rintro ⟨hl, hr, inside⟩ t ht
    have left (hs : 0 ≤ a * (l + t) + b) : 0 ≤ quadraticValue a b c t := by
      apply hl.trans (sub_nonneg.mp ?_)
      rw [diff]
      exact mul_nonneg (sub_nonneg.mpr ht.1) hs
    have right (hs : a * (t + r) + b ≤ 0) : 0 ≤ quadraticValue a b c t := by
      apply hr.trans (sub_nonpos.mp ?_)
      rw [diff]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hs
    by_cases ha : 0 < a
    · by_cases hvl : v ≤ l
      · apply left
        have hx : 0 ≤ l + t - 2 * v := by linarith only [hvl, ht.1]
        nlinarith only [mul_nonneg ha.le hx, slope_zero ha]
      by_cases hrv : r ≤ v
      · apply right
        have hx : 0 ≤ 2 * v - t - r := by linarith only [hrv, ht.2]
        nlinarith only [mul_nonneg ha.le hx, slope_zero ha]
      · apply (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * a)).1
        rw [square]
        exact add_nonneg (sq_nonneg _) (inside ha ⟨lt_of_not_ge hvl, lt_of_not_ge hrv⟩)
    · have ha' := le_of_not_gt ha
      by_cases hs : 0 ≤ 2 * a * t + b
      · apply left
        nlinarith only [hs, mul_nonneg_of_nonpos_of_nonpos ha' (sub_nonpos.mpr ht.1)]
      · apply right
        nlinarith only [lt_of_not_ge hs, mul_nonpos_of_nonpos_of_nonneg ha' (sub_nonneg.mpr ht.2)]

/-- The global sign test for arbitrary coefficient functions, including a
singleton cutoff, repeated roots, and vanishing leading coefficients. -/
theorem quadratic_nonneg_on_coupledBaseDomain_iff {q : ℝ} (hq : 0 < q) (a b c : ℝ → ℝ) :
    (∀ u v, (u, v) ∈ coupledBaseDomain q → 0 ≤ quadraticValue (a u) (b u) (c u) v) ↔
      ∀ u ∈ Icc q 1,
        0 ≤ quadraticValue (a u) (b u) (c u) (q / u) ∧
        0 ≤ quadraticValue (a u) (b u) (c u) 1 ∧
        (0 < a u → -b u / (2 * a u) ∈ Ioo (q / u) 1 → 0 ≤ 4 * a u * c u - (b u) ^ 2) := by
  have width (u : ℝ) (hu : u ∈ Icc q 1) : q / u ≤ 1 :=
    (div_le_iff₀ (hq.trans_le hu.1)).2 (by simpa only [one_mul] using hu.1)
  constructor
  · intro sign u hu
    apply (quadratic_nonneg_on_Icc_iff (width u hu)).1
    exact fun v hv => sign u v ((mem_coupledBaseDomain_iff_slice hq).2 ⟨hu, hv⟩)
  · intro checks u v huv
    obtain ⟨hu, hv⟩ := (mem_coupledBaseDomain_iff_slice hq).1 huv
    exact (quadratic_nonneg_on_Icc_iff (width u hu)).2 (checks u hu) v hv

/-- Clearing the positive denominators gives the six expressions in the rational pointwise
sign test. Each is univariate when `a`, `b`, and `c` are polynomials. -/
theorem quadratic_nonneg_on_coupledBaseDomain_iff_signs {q : ℝ} (hq : 0 < q)
    (a b c : ℝ → ℝ) :
    (∀ u v, (u, v) ∈ coupledBaseDomain q → 0 ≤ quadraticValue (a u) (b u) (c u) v) ↔
      ∀ u ∈ Icc q 1,
        0 ≤ a u + b u + c u ∧
        0 ≤ u ^ 2 * c u + q * u * b u + q ^ 2 * a u ∧
        (0 < a u → 0 < -u * b u - 2 * q * a u → 0 < b u + 2 * a u →
          0 ≤ 4 * a u * c u - (b u) ^ 2) := by
  rw [quadratic_nonneg_on_coupledBaseDomain_iff hq]
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  have pos := hq.trans_le hu.1
  have lower : u ^ 2 * quadraticValue (a u) (b u) (c u) (q / u) =
      u ^ 2 * c u + q * u * b u + q ^ 2 * a u := by
    unfold quadraticValue
    field_simp
    ring
  have vertex (ha : 0 < a u) : -b u / (2 * a u) ∈ Ioo (q / u) 1 ↔
      0 < -u * b u - 2 * q * a u ∧ 0 < b u + 2 * a u := by
    have den : 0 < 2 * a u := by positivity
    rw [mem_Ioo, div_lt_div_iff₀ pos den, div_lt_iff₀ den]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith only [h₁, h₂]
  rw [← lower, mul_nonneg_iff_of_pos_left (sq_pos_of_pos pos)]
  simp only [quadraticValue, one_pow, mul_one]
  constructor
  · rintro ⟨hl, hr, h⟩
    exact ⟨hr, hl, fun ha g k => h ha ((vertex ha).2 ⟨g, k⟩)⟩
  · rintro ⟨hr, hl, h⟩
    exact ⟨hl, hr, fun ha hv => h ha ((vertex ha).1 hv).1 ((vertex ha).1 hv).2⟩

/-- The witness polynomial with a negative disk strictly inside the allowed domain. -/
def interiorDiskPolynomial (u v : ℝ) : ℝ :=
  (u - 3 / 4) ^ 2 + (v - 2 / 3) ^ 2 - 1 / 10000

/-- The entire hyperbola and both top edges have strictly positive values.
The admissible center has exact value `-1/10000`. -/
theorem interiorDisk_boundary_counterexample :
    (∀ u v : ℝ, u = 1 ∨ v = 1 ∨ u * v = 2 / 5 → 0 < interiorDiskPolynomial u v) ∧
      ((3 / 4, 2 / 3) : ℝ × ℝ) ∈ coupledBaseDomain (2 / 5) ∧
      interiorDiskPolynomial (3 / 4) (2 / 3) = -(1 / 10000) := by
  refine ⟨?_, by norm_num [coupledBaseDomain, mem_Icc], by norm_num [interiorDiskPolynomial]⟩
  intro u v boundary
  by_contra! hn
  unfold interiorDiskPolynomial at hn
  have hu := abs_le_of_sq_le_sq'
    (show (u - 3 / 4) ^ 2 ≤ (1 / 100) ^ 2 by nlinarith only [hn, sq_nonneg (v - 2 / 3)])
    (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hv := abs_le_of_sq_le_sq'
    (show (v - 2 / 3) ^ 2 ≤ (1 / 100) ^ 2 by nlinarith only [hn, sq_nonneg (u - 3 / 4)])
    (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rcases boundary with eq | eq | eq
  · linarith only [eq, hu.2]
  · linarith only [eq, hv.2]
  · have prod := mul_le_mul (by linarith only [hu.1] : 3 / 4 - 1 / 100 ≤ u)
      (by linarith only [hv.1] : 2 / 3 - 1 / 100 ≤ v)
      (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 100) (by linarith only [hu.1] : 0 ≤ u)
    linarith only [prod, eq]

/-- The closed product domain describes the same chronological pairs as the
physical total deadline. -/
theorem scaledDecay_pair_mem_iff {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (t : ℝ≥0 × ℝ≥0) :
    (scaledDecay β t.1, scaledDecay β t.2) ∈ coupledBaseDomain q ↔
      (t.1 : ℝ) + t.2 ≤ -Real.log q / β := by
  have bound (s : ℝ≥0) : scaledDecay β s ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg s.coe_nonneg hβ.le))⟩
  have domain : (scaledDecay β t.1, scaledDecay β t.2) ∈ coupledBaseDomain q ↔
      q ≤ scaledDecay β t.1 * scaledDecay β t.2 :=
    ⟨fun h => h.2.2, fun h => ⟨bound _, bound _, h⟩⟩
  rw [domain, scaledDecay, scaledDecay, ← Real.exp_add, ← Real.log_le_iff_le_exp hq,
    le_div_iff₀ hβ]
  constructor <;> intro h <;> nlinarith only [h]

/-- A strictly positive linear combination of the actual fixed-state row
residuals on every admissible base pair excludes the Euler endpoint from its hull.
A nonnegative polynomial equal to this combination plus a negative constant
supplies the strict sign. -/
theorem eulerPair_not_mem_pointwiseTimeHull_of_rowSeparator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U V : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℕ) {β : ℝ} (hβ : 0 < β)
    (eu : ∀ i, A.toEuclideanLin (U i) = (β * (a i : ℝ)) • U i)
    (ev : ∀ j, B.toEuclideanLin (V j) = (β * (b j : ℝ)) • V j)
    (h : ℝ≥0 × ℝ≥0) (x : EuclideanSpace ℝ ι) (d : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (strict : ∀ u v, (u, v) ∈ coupledBaseDomain q →
      0 < ∑ j, d j * stateRowResidual U V a b β h x u v j) :
    eulerPair A B h x ∉ pointwiseTimeHull A B x (-Real.log q / β) := by
  intro feasible
  obtain ⟨K, inst, w, t, hw, mass, ht, eq⟩ := mem_pointwiseTimeHull_iff.mp feasible
  let z (k : K) (j : ι) := stateRowResidual U V a b β h x
    (scaledDecay β (t k).1) (scaledDecay β (t k).2) j
  have rows (j : ι) : ∑ k, w k * z k j = 0 :=
    (pointwise_mixture_iff_rowResidual hA hB U V a b hβ.le eu ev h x w t mass).1 eq j
  have positive (k : K) : 0 < ∑ j, d j * z k j :=
    strict _ _ ((scaledDecay_pair_mem_iff hβ hq _).2 (ht k))
  have cancel : (∑ k, w k * ∑ j, d j * z k j) = 0 := calc
    _ = ∑ j, d j * ∑ k, w k * z k j := by
      simp only [Finset.mul_sum, mul_left_comm (w _) (d _)]
      exact Finset.sum_comm
    _ = 0 := by simp only [rows, mul_zero, Finset.sum_const_zero]
  obtain ⟨k, hk, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ => hw k).1
    (mass ▸ zero_lt_one : 0 < ∑ k, w k)
  exact (Finset.sum_pos' (fun k _ => mul_nonneg (hw k) (positive k).le)
    ⟨k, hk, mul_pos hkpos (positive k)⟩).ne' cancel

/-- info: 'Max.BackwardEulerCoupled.quadratic_nonneg_on_coupledBaseDomain_iff_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_nonneg_on_coupledBaseDomain_iff_signs

/-- info: 'Max.BackwardEulerCoupled.interiorDisk_boundary_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interiorDisk_boundary_counterexample

/-- info: 'Max.BackwardEulerCoupled.eulerPair_not_mem_pointwiseTimeHull_of_rowSeparator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerPair_not_mem_pointwiseTimeHull_of_rowSeparator

end

end Max.BackwardEulerCoupled
