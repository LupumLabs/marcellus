import Max.Hypotheses.PolyMax.Height.Peak
import Max.Hypotheses.PolyMax.Peaks
import Mathlib.Order.Interval.Set.Infinite

/-! # Sampling an open set cut out by a polynomial

Multiply by one factor per coordinate to exclude the boundary.
A nonzero polynomial cannot vanish on any open box.
-/

namespace Max.Hypotheses.PolyMax.Height

open MvPolynomial Filter Topology Sampling

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {P : Poly ι} {d b : ℕ} {U : (ι → ℝ) → Prop}

theorem frequently_ne (ne : P ≠ 0) (x : ι → ℝ) : ∃ᶠ y in 𝓝 x, value P y ≠ 0 := by
  intro bad
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp bad
  apply ne
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) (Int.cast_injective (α := ℝ))
  refine MvPolynomial.funext_set (fun i => Set.Ioo (x i-ε) (x i+ε))
    (fun _ => Set.Ioo_infinite (by linarith)) fun y hy => ?_
  rw [MvPolynomial.eval_map,map_zero,map_zero]
  apply not_not.mp
  apply ball
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff pos]
  intro i
  obtain ⟨lo,hi⟩ := hy i (Set.mem_univ _)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith

private def boundary (ι : Type) [Fintype ι] : Poly ι := ∏ i, (1 - X i ^ 2)

private theorem boundary_ne : boundary ι ≠ 0 := by
  intro eq
  have h := congrArg (fun P => value P 0) eq
  simp [boundary] at h

private theorem boundary_zero (z : ι → ℝ) (hz : ‖z‖ = 1) : value (boundary ι) z = 0 := by
  classical
  have small : ¬∀ i, ‖z i‖ < 1 := mt (pi_norm_lt_iff one_pos).mpr hz.not_lt
  push Not at small
  obtain ⟨i,hi⟩ := small
  have eq : |z i| = 1 := by
    rw [← Real.norm_eq_abs]
    exact ((pi_norm_le_iff_of_nonneg zero_le_one).mp hz.le i).antisymm hi
  rw [boundary,value_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [← sq_abs (z i),eq]

private theorem boundary_degree : (boundary ι).totalDegree ≤ 2 * Fintype.card ι := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have h (i : ι) : (1 - X i ^ 2 : Poly ι).totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_pow ..).trans (by simp)))
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem boundary_weight : weight (boundary ι) ≤ 2 ^ Fintype.card ι := by
  refine (weight_prod_le _ _).trans ?_
  have h (i : ι) : weight (1 - X i ^ 2 : Poly ι) ≤ 2 :=
    (weight_sub_le ..).trans ((Nat.add_le_add_left (weight_pow_le _ _) _).trans (by simp))
  simpa using Finset.prod_le_prod' (s := Finset.univ) (fun i _ => h i)

/-- Any uniform relation budget gives a common mesh for the open labels. -/
theorem sample_open_of_relation {k : ℕ}
    (rel : ∀ F : Poly ι, F.totalDegree ≤ d → weight F ≤ 2^b → Peak.Relation F k)
    (ne : P ≠ 0)
    (deg : P.totalDegree + 2 * Fintype.card ι ≤ d)
    (size : weight P * 2 ^ Fintype.card ι ≤ 2^b)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x : ι → ℝ} (inside : ‖x‖ < 1) (good : ∀ᶠ z in 𝓝 x, U z) :
    let N := mesh (Fintype.card ι) d b k
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ < 1 ∧
      value P (grid p N) ≠ 0 ∧ U (grid p N) := by
  have near := continuous_norm.continuousAt.eventually (gt_mem_nhds inside)
  obtain ⟨z,live,hz,h⟩ :=
    ((frequently_ne (mul_ne_zero ne boundary_ne) x).and_eventually (near.and good)).exists
  have deg' := (totalDegree_mul P (boundary ι)).trans
    ((Nat.add_le_add_left boundary_degree _).trans deg)
  have size' := (weight_mul_le P (boundary ι)).trans
    ((Nat.mul_le_mul_left _ boundary_weight).trans size)
  obtain ⟨p,bound,inner,ok,hp⟩ :=
    sample_of_relation (rel _ deg' size') deg' size'
      (fun y hy => by rw [value_mul,boundary_zero y hy,mul_zero])
      (fun y hy => stable y (left_ne_zero_of_mul (by rwa [← value_mul]))) (le_of_lt hz) live h
  rw [value_mul] at ok
  exact ⟨p,bound,inner,left_ne_zero_of_mul ok,hp⟩

/-- The starting open set may meet the zero set, even if the
objective vanishes at the supplied interior point itself. -/
theorem sample_open (ne : P ≠ 0)
    (deg : P.totalDegree + 2 * Fintype.card ι ≤ d)
    (size : weight P * 2 ^ Fintype.card ι ≤ 2^b)
    (stable : ∀ z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, U w ↔ U z)
    {x : ι → ℝ} (inside : ‖x‖ < 1) (good : ∀ᶠ z in 𝓝 x, U z) :
    let N := gridSize (Fintype.card ι) d b
    ∃ p : ι → ℤ, (∀ i, (p i).natAbs ≤ N) ∧ ‖grid p N‖ < 1 ∧
      value P (grid p N) ≠ 0 ∧ U (grid p N) :=
  sample_open_of_relation (fun _ h g => Peak.relation h g) ne deg size stable inside good

/-- A finite family of disjoint labels, locally constant off a hypersurface.
Each label has to hold on a neighborhood of some point of the open cube.
Disconnected labels need no choice of a preferred component. -/
theorem label_bound {J : Type*} [Fintype J] {L : J → (ι → ℝ) → Prop}
    (ne : P ≠ 0) (pos : 0 < d) (deg : P.totalDegree + 2 * Fintype.card ι ≤ d)
    (stable : ∀ i z, value P z ≠ 0 → ∀ᶠ w in 𝓝 z, L i w ↔ L i z)
    (witness : ∀ i, ∃ z, ‖z‖ < 1 ∧ ∀ᶠ y in 𝓝 z, L i y)
    (unique : ∀ i j z, value P z ≠ 0 → L i z → L j z → i = j) :
    Fintype.card J ≤ (2*d) ^ Fintype.card ι := by
  classical
  let Q := P * boundary ι
  have nd : Q ≠ 0 := mul_ne_zero ne boundary_ne
  have degree : Q.totalDegree ≤ d :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left boundary_degree _).trans deg)
  have nz (z) (h : value Q z ≠ 0) : value P z ≠ 0 :=
    left_ne_zero_of_mul (by rwa [← value_mul])
  let K (i : J) := Metric.closedBall (0 : ι → ℝ) 1 ∩ {z | value Q z ≠ 0 ∧ ¬ L i z}ᶜ
  have side (i) {z} (hz : z ∈ K i) (live : value Q z ≠ 0) : L i z := by
    by_contra bad
    exact hz.2 ⟨live,bad⟩
  let F := MvPolynomial.map (Int.castRingHom ℝ) Q
  have map_deg : F.totalDegree ≤ Q.totalDegree := Finset.sup_mono (support_map_subset ..)
  have live (z) : 0 < eval z (F^2) ↔ value Q z ≠ 0 := by
    simp only [F,map_pow,sq_pos_iff,eval_map,value]
  refine peak_bound (p := F^2) (K := K) (by positivity)
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (map_deg.trans degree))) ?_ ?_ ?_ ?_
  · intro i
    exact (isCompact_closedBall ..).inter_right
      (open_live_not (differentiable_value Q).continuous (U := L i)
        (fun z h => stable i z (nz z h))).isClosed_compl
  · intro i z hz h
    have ok := (live z).mp h
    have inside : ‖z‖ < 1 := interior_of_live
      (fun x hx => by simp only [Q,value_mul,boundary_zero x hx,mul_zero])
      (by simpa [Metric.mem_closedBall] using hz.1) ok
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds inside),
      stable i z (nz _ ok)] with w hw eq
    exact ⟨by simpa [Metric.mem_closedBall] using hw.le,fun h => h.2 (eq.mpr (side i hz ok))⟩
  · intro i
    obtain ⟨x,hx,l⟩ := witness i
    obtain ⟨z,ok,hz,h⟩ := ((frequently_ne nd x).and_eventually
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).and l)).exists
    exact ⟨z,⟨by simpa [Metric.mem_closedBall] using hz.le,fun h' => h'.2 h⟩,(live z).mpr ok⟩
  intro i j z hi hj h
  have ok := (live z).mp h
  exact unique i j z (nz z ok) (side i hi ok) (side j hj ok)

end
end Max.Hypotheses.PolyMax.Height
