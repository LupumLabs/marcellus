import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Triangle

/-! # Polynomial evaluation on a finite set of rational points

Products of separating affine functions give the indicator basis on any finite
subset of the plane. Consequently evaluation has full row rank in every degree
at least the size of the set. This bound also handles the empty set directly.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Interpolate

open MvPolynomial Module Filtration Triangle

set_option autoImplicit false
noncomputable section

variable {s : Finset Point} {a b : Point} {n : ℕ} {p : Plane}

/-- Evaluation at a rational pair. -/
def atPoint (a : Point) : Plane →+* ℚ := eval ![a.1, a.2]

def evaluation (s : Finset Point) (n : ℕ) : Low n →ₗ[ℚ] (s → ℚ) where
  toFun f := fun x => atPoint x.1 f.1
  map_add' f g := by ext x; simp
  map_smul' r f := by
    ext x
    simp [smul_eq_C_mul, atPoint]

/-- Use the horizontal coordinate unless it fails to separate the two points. -/
def separate (a b : Point) : Plane :=
  if a.1 = b.1 then C (a.2 - b.2)⁻¹ * (X 1 - C b.2)
  else C (a.1 - b.1)⁻¹ * (X 0 - C b.1)

theorem degree_separate (a b : Point) : (separate a b).totalDegree ≤ 1 := by
  have h (i : Fin 2) (u v : ℚ) : (C u * (X i - C v)).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  unfold separate
  split <;> exact h _ _ _

theorem separate_self (hne : a ≠ b) : atPoint a (separate a b) = 1 := by
  by_cases e : a.1 = b.1
  · have h : a.2 ≠ b.2 := fun h => hne (Prod.ext e h)
    simp [atPoint, separate, e, sub_ne_zero.mpr h]
  simp [atPoint, separate, e, sub_ne_zero.mpr e]

theorem separate_other (a b : Point) : atPoint b (separate a b) = 0 := by
  unfold separate
  split <;> simp [atPoint]

def indicator (s : Finset Point) (a : Point) : Plane :=
  ∏ b ∈ s.erase a, separate a b

theorem indicator_self (s : Finset Point) (a : Point) : atPoint a (indicator s a) = 1 := by
  rw [indicator, map_prod]
  exact Finset.prod_eq_one fun b hb => separate_self (Finset.mem_erase.mp hb).1.symm

theorem indicator_other (hb : b ∈ s) (hne : a ≠ b) : atPoint b (indicator s a) = 0 := by
  rw [indicator, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hb⟩) (separate_other a b)

theorem degree_indicator (s : Finset Point) (a : Point) :
    (indicator s a).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => degree_separate a i).trans ?_
  simpa using Finset.card_le_card (Finset.erase_subset a s)

def interpolate (s : Finset Point) (f : s → ℚ) : Plane :=
  ∑ i : s, C (f i) * indicator s i

theorem degree_interpolate (f : s → ℚ) : (interpolate s f).totalDegree ≤ s.card := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact degree_indicator _ _

theorem eval_interpolate (f : s → ℚ) (x : s) : atPoint x (interpolate s f) = f x := by
  rw [interpolate, map_sum, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · rw [map_mul, indicator_self, mul_one]
    exact eval_C _
  intro y _ hy
  rw [map_mul, indicator_other x.2 (fun e => hy (Subtype.ext e)), mul_zero]

theorem surjective (h : s.card ≤ n) : Function.Surjective (evaluation s n) := by
  intro f
  refine ⟨⟨interpolate s f, (mem_restrictTotalDegree ..).mpr ((degree_interpolate f).trans h)⟩,
    ?_⟩
  ext x
  exact eval_interpolate f x

theorem rank (h : s.card ≤ n) :
    s.card + finrank ℚ (LinearMap.ker (evaluation s n)) = finrank ℚ (Low n) := by
  have e := (evaluation s n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective h), finrank_top, finrank_pi,
    Fintype.card_coe] at e
  exact e

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Interpolate
