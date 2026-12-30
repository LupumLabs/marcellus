import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUpperScalar
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayField

/-! # Exclusion above all covered near sources

At a genuine maximum the signed height moment is strictly negative by the
vertical field equation and the planar trace test. Under the coverage
condition the sign persists at every higher observation. The curvature
inequality then makes the normalized field derivative strictly increasing.
Hence there is no higher equilibrium at all on this ray.

In particular two maxima on this bisector ray cannot both be above a single
near pole on the same ray. The far sites may have arbitrary positions in
the closed far side, and the two negative strengths need not agree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUpper

open Electrostatics Challenge Ridge RidgeFar RidgeAxisFrame RidgeRayScalar RidgeRayField
  RidgeRayUpperScalar Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e : Space} {b x y : ℝ} (A : Axes p i l v e b)

/-- All unmarked sites pass the geometric condition at height x. -/
def Covers (x : ℝ) := ∀ j, j ≠ i → j ≠ l → Covered (B A j) (A.z j) x

/-- The sum of source heights weighted by the actual inverse-cube weights. -/
def moment (q : Fin n → ℝ) (y : ℝ) := ∑ j, weight p q (A.axis y) j * A.z j

theorem mark {j : Fin n} (hm : j = i ∨ j = l) : A.z j = 0 ∧ B A j = A.L ^ 2 := by
  have eq := proj A j 0
  obtain ⟨hi,hl⟩ := A.mark_dot 0
  have hz : A.z j = 0 := by
    rcases hm with rfl | rfl <;> linarith
  refine ⟨hz,?_⟩
  rw [B, hz, dist_comm]
  rcases hm with rfl | rfl
  · simpa using (A.mark_dist 0).1
  simpa using (A.mark_dist 0).2

theorem covered (h : Covers A x) (xy : x ≤ y) (j : Fin n) : Covered (B A j) (A.z j) y := by
  by_cases hm : j = i ∨ j = l
  · exact .inl (mark A hm).1.le
  exact upward (h j (not_or.mp hm).1 (not_or.mp hm).2) xy

theorem away (h : Covers A x) (hx : 0 < x) (xy : x ≤ y) (j : Fin n) : A.axis y ≠ p j := by
  have hz := (below hx (covered A h le_rfl j)).trans_le xy
  intro he
  have eq := proj A j y
  rw [he,sub_self,inner_zero_left] at eq
  exact (sub_pos.mpr hz).ne eq

theorem moment_neg (hx : 0 < x) (h : Maximum p q v b (A.axis x)) :
    moment A q x < 0 := by
  obtain ⟨off,root⟩ := mem_iff.mp h.1
  have mass := ((Offplane.crest_iff A.f.unit A.f.level h.2.1 off).mp h.2.2).1
  have z := congrArg (fun X => ⟪X,A.u⟫) root
  simp only [field, sum_inner, real_inner_smul_left, proj, mul_sub, sum_sub_distrib,
    ← sum_mul, inner_zero_left] at z
  exact (sub_eq_zero.mp z).symm.trans_lt (mul_neg_of_neg_of_pos mass hx)

/-- The height-cubed multiple of the signed moment is nonincreasing above x. -/
theorem moment_le (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Covers A x)
    (hx : 0 < x) (xy : x ≤ y) : y ^ 3 * moment A q y ≤ x ^ 3 * moment A q x := by
  rw [moment,moment,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hm : j = i ∨ j = l
  · simp [(mark A hm).1]
  have hq := pos j (not_or.mp hm).1 (not_or.mp hm).2
  have le := decreasing (B_nonneg A j) hx xy (covered A h le_rfl j)
    (dist_pos.mpr (away A h hx le_rfl j)) (dist_pos.mpr (away A h hx xy j))
    (dist_sq A j x) (dist_sq A j y)
  unfold weight
  linear_combination (q j) * le

private theorem bound (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Covers A y)
    (hy : 0 < y) : 0 ≤ total A q slope y + rate (A.L ^ 2) y * moment A q y := by
  rw [total,moment,mul_sum,← sum_add_distrib]
  refine sum_nonneg fun j _ => ?_
  by_cases hm : j = i ∨ j = l
  · obtain ⟨hz,hB⟩ := mark A hm
    simp [hz,hB,RidgeRayUpperScalar.slope,curve,P,L]
  have hq := pos j (not_or.mp hm).1 (not_or.mp hm).2
  have le := corrected (pow_pos A.pos 2) (B_nonneg A j) hy (covered A h le_rfl j)
    (dist_pos.mpr (away A h hy le_rfl j)) (dist_sq A j y)
  unfold weight
  linear_combination (q j) * le

/-- Strict positivity of the total normalized curvature above a genuine maximum. -/
theorem slope_pos (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Covers A x)
    (hx : 0 < x) (xy : x ≤ y) (hm : Maximum p q v b (A.axis x)) :
    0 < total A q slope y := by
  have hy := hx.trans_le xy
  have neg := (moment_le A pos h hx xy).trans_lt
    (mul_neg_of_pos_of_neg (pow_pos hx _) (moment_neg A hx hm))
  have mn := neg_of_mul_neg_right neg (pow_pos hy _).le
  have hr : 0 < rate (A.L ^ 2) y := by
    have hL := A.pos
    have hc := RidgeAxisScalar.cube_pos (pow_pos hL 2) y
    unfold rate
    positivity
  have nonneg := bound A pos (fun j _ _ => covered A h xy j) hy
  linarith [mul_neg_of_pos_of_neg hr mn]

private theorem first (q : Fin n → ℝ) (hy : 0 < y) (off : ∀ j, A.axis y ≠ p j) :
    HasDerivAt (total A q W) (y / (A.L ^ 2 + y ^ 2) ^ 2 * total A q J y) y := by
  unfold total
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  rw [mul_left_comm]
  exact (hW (pow_pos A.pos 2) hy (D_pos A (off j))).const_mul (q j)

private theorem second (q : Fin n → ℝ) (hy : 0 < y) (off : ∀ j, A.axis y ≠ p j) :
    HasDerivAt (total A q J) (total A q slope y) y := by
  unfold total
  apply HasDerivAt.fun_sum
  intro j _
  exact (hJ (pow_pos A.pos 2) hy (D_pos A (off j))).const_mul (q j)

/-- At every higher point of the ray the vertical field component is strictly positive. -/
theorem vertical_pos (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (h : Covers A x)
    (hx : 0 < x) (xy : x < y) (hm : Maximum p q v b (A.axis x)) :
    0 < RidgeAxisField.vertical A q y := by
  have dj (t : ℝ) (ht : x ≤ t) := second A q (hx.trans_le ht) (away A h hx ht)
  have dw (t : ℝ) (ht : x ≤ t) := first A q (hx.trans_le ht) (away A h hx ht)
  have rising : StrictMonoOn (total A q J) (Set.Ici x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici ..)
    · exact fun t ht => (dj t ht).continuousAt.continuousWithinAt
    intro t ht
    have ge : x ≤ t := interior_subset ht
    rw [(dj t ge).deriv]
    exact slope_pos A pos h hx ge hm
  obtain ⟨zero,up⟩ := crossing A hx hm
  have grows : StrictMonoOn (total A q W) (Set.Ici x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici ..)
    · exact fun t ht => (dw t ht).continuousAt.continuousWithinAt
    intro t ht
    have ge : x ≤ t := interior_subset ht
    rw [(dw t ge).deriv]
    have hp := hx.trans_le ge
    exact mul_pos (by positivity) (up.trans_le (rising.monotoneOn Set.self_mem_Ici ge ge))
  have eq := normalized A q (hx.trans xy)
  have high := zero.symm.trans_lt (grows Set.self_mem_Ici xy.le xy)
  exact pos_of_mul_pos_left (eq.trans_gt (mul_pos (hx.trans xy) high))
    (RidgeAxisScalar.cube_pos (pow_pos A.pos 2) _).le

/-- A one-near pole with arbitrary closed far sources. Even if this pole
is displaced horizontally, a covered maximum excludes all higher equilibria. -/
theorem single (s : Single p q i l k v e b) (hx : 0 < x) (xy : x < y)
    (cover : Covered (B A k) (A.z k) x) (hm : Maximum p q v b (A.axis x)) :
    A.axis y ∉ equilibria q p := by
  have all : Covers A x := by
    intro j ji jl
    by_cases jk : j = k
    · exact jk.symm ▸ cover
    exact .inl (le_of_not_gt fun up => (s.far j ji jl jk).not_gt ((A.mem_side _).mpr up))
  have hp := vertical_pos A (fun j ji jl => (s.pos j ji jl).le) all hx xy hm
  intro root
  rw [RidgeAxisField.vertical,(mem_iff.mp root).2,inner_zero_left] at hp
  exact lt_irrefl _ hp

/-- No offset restriction on any far site. At most one maximum lies above an
axial near pole on the same bisector ray. -/
theorem axial (s : Single p q i l k v e b) (equidistant : dist (p k) (p i) = dist (p k) (p l))
    (above : A.z k < x) (xy : x < y) (hm : Maximum p q v b (A.axis x)) :
    A.axis y ∉ equilibria q p := by
  have hk : 0 < A.z k := (A.mem_side _).mp s.near
  refine single A s (hk.trans above) xy (.inr ⟨hk,above,?_⟩) hm
  rw [B, A.site k equidistant, dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUpper
