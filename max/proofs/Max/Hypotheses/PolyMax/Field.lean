import Max.Hypotheses.PolyMax.Components
import Max.Hypotheses.PolyMax.Basic

/-! # Counting components of a small Coulomb field from polynomial approximations

The charts need cover only the selected witnesses. They may overlap,
and neither their maps nor their accepted loci need be injective.
-/

namespace Max.Hypotheses.PolyMax

open Max.Hypotheses.Electrostatics
open MvPolynomial Set

set_option autoImplicit false
noncomputable section

abbrev Parameter := Fin 3 → ℝ

variable {ι ι' κ : Type*} [Fintype ι] [Nonempty ι]

/-- Nearest-site distance times the absolute inverse-cube weight sum. -/
def scale (p : ι → Space) (q : ι → ℝ) (x : Space) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty fun i => dist x (p i)) *
    ∑ i, |weight p q x i|

def smallField (p : ι → Space) (q : ι → ℝ) (τ : ℝ) : Set Space :=
  {x | (∀ i, x ≠ p i) ∧ ‖field p q x‖ < τ * scale p q x}

/-- A common positive multiplier clears denominators of both approximations. -/
structure FieldChart where
  lo : Parameter
  hi : Parameter
  point : Parameter → Space
  multiplier : Parameter → ℝ
  size : MvPolynomial (Fin 3) ℝ
  approx : Fin 3 → MvPolynomial (Fin 3) ℝ

namespace FieldChart

def value (c : FieldChart) (z : Parameter) : Space :=
  WithLp.toLp 2 (fun i => eval z (c.approx i))

structure Controls (c : FieldChart) (p : ι → Space) (q : ι → ℝ) (τ : ℝ) (d : ℕ) : Prop where
  continuous : ContinuousOn c.point (Box c.lo c.hi)
  away : ∀ z ∈ Box c.lo c.hi, ∀ i, c.point z ≠ p i
  degree : c.size.totalDegree ≤ d
  coord : ∀ i, (c.approx i).totalDegree ≤ d
  positive : ∀ z ∈ Box c.lo c.hi, 0 < c.multiplier z
  lower : ∀ z ∈ Box c.lo c.hi, c.multiplier z * scale p q (c.point z) ≤ 2 * eval z c.size
  upper : ∀ z ∈ Box c.lo c.hi, eval z c.size ≤ 2 * (c.multiplier z * scale p q (c.point z))
  error : ∀ z ∈ Box c.lo c.hi,
    ‖c.multiplier z • field p q (c.point z) - c.value z‖ ≤ τ / 16 * eval z c.size

variable {c : FieldChart} {p : ι → Space} {q : ι → ℝ} {τ : ℝ} {d : ℕ}

private def test (c : FieldChart) (τ : ℝ) :=
  (C (τ/4) * c.size)^2 - ∑ i, c.approx i ^ 2

private theorem Controls.degree_test (h : c.Controls p q τ d) :
    (c.test τ).totalDegree ≤ 2 * d := by
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  · refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ ?_)
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using h.degree)
  · exact totalDegree_finsetSum_le fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (h.coord i))

private theorem Controls.test_iff (h : c.Controls p q τ d)
    {z : Parameter} (hz : z ∈ Box c.lo c.hi) :
    0 < eval z (c.test τ) ↔ ‖c.value z‖ < τ / 4 * eval z c.size := by
  have nn := (norm_nonneg _).trans (h.error z hz)
  have sq : ‖c.value z‖ ^ 2 = ∑ i, eval z (c.approx i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp only [test, map_sub, map_pow, map_mul, eval_C, map_sum, sub_pos, ← sq]
  exact sq_lt_sq₀ (norm_nonneg _) (by linarith)

private theorem Controls.accept (h : c.Controls p q τ d) (ht : 0 < τ)
    {z : Parameter} (hz : z ∈ Box c.lo c.hi)
    (low : ‖field p q (c.point z)‖ ≤ τ / 16 * scale p q (c.point z))
    (pos : 0 < scale p q (c.point z)) :
    0 < eval z (c.test τ) := by
  apply (h.test_iff hz).mpr
  have ne := norm_sub_norm_le (c.value z) (c.multiplier z • field p q (c.point z))
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (h.positive z hz).le] at ne
  linarith only [ne, h.error z hz, mul_le_mul_of_nonneg_left low (h.positive z hz).le,
    mul_le_mul_of_nonneg_left (h.lower z hz) ht.le, mul_pos ht (mul_pos (h.positive z hz) pos)]

private theorem Controls.sound (h : c.Controls p q τ d) (ht : 0 < τ)
    {z : Parameter} (hz : z ∈ Box c.lo c.hi) (pass : 0 < eval z (c.test τ)) :
    c.point z ∈ smallField p q τ := by
  refine ⟨h.away z hz, lt_of_mul_lt_mul_left ?_ (h.positive z hz).le⟩
  have ne := norm_sub_norm_le (c.multiplier z • field p q (c.point z)) (c.value z)
  rw [norm_smul, Real.norm_of_nonneg (h.positive z hz).le] at ne
  have lt := (h.test_iff hz).mp pass
  linarith only [ne, lt, h.error z hz, norm_nonneg (c.value z),
    mul_le_mul_of_nonneg_left (h.upper z hz) ht.le]

/-- Each represented component has a low-residual witness. -/
theorem Controls.count [Fintype ι'] (h : c.Controls p q τ d) (ht : 0 < τ)
    {z : ι' → Parameter} (mem : ∀ i, z i ∈ Box c.lo c.hi)
    (pos : ∀ i, 0 < scale p q (c.point (z i)))
    (low : ∀ i, ‖field p q (c.point (z i))‖ ≤ τ / 16 * scale p q (c.point (z i)))
    (sep : Function.Injective fun i => connectedComponentIn (smallField p q τ) (c.point (z i))) :
    Fintype.card ι' ≤ (2*d+6)^3 := by
  have pass (i : ι') := h.accept ht (mem i) (low i) (pos i)
  suffices Function.Injective (fun i => connectedComponentIn
      (Box c.lo c.hi ∩ {y | 0 < eval y (c.test τ)}) (z i)) by
    simpa using box_component_bound h.degree_test mem pass this
  intro i j eq
  let U := Box c.lo c.hi ∩ {y | 0 < eval y (c.test τ)}
  let A := connectedComponentIn U (z i)
  have sub : A ⊆ U := connectedComponentIn_subset ..
  have here : z i ∈ A := mem_connectedComponentIn ⟨mem i, pass i⟩
  have there : z j ∈ A := by
    rw [show A = connectedComponentIn U (z j) from eq]
    exact mem_connectedComponentIn ⟨mem j, pass j⟩
  have con := (show IsPreconnected A from isPreconnected_connectedComponentIn).image c.point
    (h.continuous.mono (sub.trans inter_subset_left))
  have good : c.point '' A ⊆ smallField p q τ := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.sound ht (sub hy).1 (sub hy).2
  exact sep (connectedComponentIn_eq (con.subset_connectedComponentIn
    (mem_image_of_mem _ here) good (mem_image_of_mem _ there)))

end FieldChart

variable {p : ι → Space} {q : ι → ℝ} {τ : ℝ} {d : ℕ} [Fintype κ] [Fintype ι']

/-- The family can depend on the finite list of witnesses. -/
theorem component_count (c : κ → FieldChart) (ht : 0 < τ)
    (valid : ∀ k, (c k).Controls p q τ d) {x : ι' → Space}
    (cover : ∀ i, ∃ k, ∃ z ∈ Box (c k).lo (c k).hi, (c k).point z = x i)
    (pos : ∀ i, 0 < scale p q (x i))
    (low : ∀ i, ‖field p q (x i)‖ ≤ τ / 16 * scale p q (x i))
    (sep : Function.Injective fun i => connectedComponentIn (smallField p q τ) (x i)) :
    Fintype.card ι' ≤ Fintype.card κ * (2*d+6)^3 := by
  classical
  choose k z mem eq using cover
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv k), Fintype.card_sigma]
  suffices ∀ j, Fintype.card {i // k i = j} ≤ (2*d+6)^3 by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => this j
  intro j
  have hj (i : {i // k i = j}) : (c j).point (z i) = x i := by simpa only [i.property] using eq i.val
  refine (valid j).count ht (z := fun i : {i // k i = j} => z i)
    (fun i => by simpa only [i.property] using mem i.val) (fun i => ?_) (fun i => ?_) ?_
  · rw [hj]
    exact pos i
  · rw [hj]
    exact low i
  · intro i l h
    simp only [hj] at h
    exact Subtype.ext (sep h)

/-- Count equilibria separated by components, with no regularity hypothesis.
The degree in the shell construction is measured after clearing denominators. -/
theorem equilibrium_count (c : κ → FieldChart) (ht : 0 < τ)
    (valid : ∀ k, (c k).Controls p q τ d) {x : ι' → Space}
    (nonzero : ∀ i, q i ≠ 0) (roots : ∀ i, Equilibrium p q (x i))
    (cover : ∀ i, ∃ k, ∃ z ∈ Box (c k).lo (c k).hi, (c k).point z = x i)
    (sep : Function.Injective fun i => connectedComponentIn (smallField p q τ) (x i)) :
    Fintype.card ι' ≤ Fintype.card κ * (2*d+6)^3 := by
  have pos (i : ι') : 0 < scale p q (x i) := by
    have dist_pos' (j : ι) : 0 < dist (x i) (p j) := dist_pos.mpr ((roots i).1 j)
    refine mul_pos (by rw [Finset.lt_inf'_iff]; exact fun j _ => dist_pos' j) ?_
    exact Finset.sum_pos (fun j _ => abs_pos.mpr
      (div_ne_zero (nonzero j) (pow_ne_zero _ (dist_pos' j).ne'))) Finset.univ_nonempty
  refine component_count c ht valid cover pos (fun i => ?_) sep
  rw [(roots i).2, norm_zero]
  exact (mul_pos (by positivity) (pos i)).le

end
end Max.Hypotheses.PolyMax
