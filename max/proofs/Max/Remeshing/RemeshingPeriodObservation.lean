import Max.Remeshing.RemeshingMassChebyshevTail
import Max.Remeshing.RemeshingMassTailGeometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded signed period observation

Subtracting the edge midpoint value from the cell mean spreads the boundary
period over the transition of a vertex cutoff. The difference from the
original period row is an exact multiple of signed face circulation.
-/

namespace Max.RemeshingPeriodObservation

open Matrix
open scoped BigOperators

set_option autoImplicit false

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]

/-- A signed row assembled from the cell and edge averages of the same cutoff. -/
def cutoffRow {K : Type*} [CommRing K] (curl : Matrix Cell Edge K)
    (mean : Cell → K) (midpoint : Edge → K) (e : Edge) : K :=
  ∑ c, curl c e * (mean c - midpoint e)

omit [Fintype Edge] in
/-- The cutoff is one on the inner boundary and zero on the outer boundary.
The specified inner period has opposite sign to the induced face boundary. -/
theorem cutoffRow_eq {K : Type*} [CommRing K] (curl : Matrix Cell Edge K)
    (mean : Cell → K) (midpoint period : Edge → K)
    (boundary : ∀ e, -(∑ c, curl c e) * midpoint e = period e) :
    cutoffRow curl mean midpoint = period + curlᵀ.mulVec mean := by
  funext e
  simp only [cutoffRow, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← boundary e]
  ring

/-- For a nonclosed cochain, the weighted curl is the exact observation defect. -/
theorem cutoffRow_pairing {K : Type*} [CommRing K] (curl : Matrix Cell Edge K)
    (mean : Cell → K) (midpoint period z : Edge → K)
    (boundary : ∀ e, -(∑ c, curl c e) * midpoint e = period e) :
    cutoffRow curl mean midpoint ⬝ᵥ z = period ⬝ᵥ z + mean ⬝ᵥ curl.mulVec z := by
  rw [cutoffRow_eq curl mean midpoint period boundary, add_dotProduct,
    dotProduct_comm (curlᵀ.mulVec mean) z, Matrix.dotProduct_mulVec,
    dotProduct_comm (z ᵥ* curlᵀ) mean, Matrix.vecMul_transpose]

/-- On every closed field the supported row reads the original signed period. -/
theorem cutoffRow_pairing_of_closed {K : Type*} [CommRing K] (curl : Matrix Cell Edge K)
    (mean : Cell → K) (midpoint period z : Edge → K)
    (boundary : ∀ e, -(∑ c, curl c e) * midpoint e = period e)
    (closed : curl.mulVec z = 0) :
    cutoffRow curl mean midpoint ⬝ᵥ z = period ⬝ᵥ z := by
  rw [cutoffRow_pairing curl mean midpoint period z boundary, closed, dotProduct_zero, add_zero]

omit [Fintype Edge] in
/-- Cells on which the cutoff is constant contribute zero to the row. -/
theorem cutoffRow_eq_zero {K : Type*} [CommRing K] (curl : Matrix Cell Edge K)
    (mean : Cell → K) (midpoint : Edge → K) (e : Edge)
    (constant : ∀ c, curl c e ≠ 0 → mean c = midpoint e) :
    cutoffRow curl mean midpoint e = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  by_cases zero : curl c e = 0
  · simp only [zero, zero_mul]
  · rw [constant c zero, sub_self, mul_zero]

/-- The nonzero rows in a column of the signed incidence. -/
noncomputable def incidentFaces (curl : Matrix Cell Edge ℝ) (e : Edge) : Finset Cell := by
  classical
  exact Finset.univ.filter fun c => curl c e ≠ 0

omit [Fintype Edge] in
@[simp] theorem mem_incidentFaces (curl : Matrix Cell Edge ℝ) (c : Cell) (e : Edge) :
    c ∈ incidentFaces curl e ↔ curl c e ≠ 0 := by
  classical
  simp [incidentFaces]

omit [Fintype Edge] in
private theorem cutoffRow_eq_incident_sum (curl : Matrix Cell Edge ℝ)
    (mean : Cell → ℝ) (midpoint : Edge → ℝ) (e : Edge) :
    cutoffRow curl mean midpoint e =
      ∑ c ∈ incidentFaces curl e, curl c e * (mean c - midpoint e) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ outside
  have zero : curl c e = 0 := by simpa only [mem_incidentFaces, not_not] using outside
  simp only [zero, zero_mul]

/-- At most two cells meet each edge, with three edges per cell. The row
bound charges the square of each local deviation to the cells. -/
theorem cutoffRow_norm_sq_le (curl : Matrix Cell Edge ℝ)
    (mean : Cell → ℝ) (midpoint : Edge → ℝ) (cellBound : Cell → ℝ)
    (faceCard : ∀ e, (incidentFaces curl e).card ≤ 2)
    (edgeCard : ∀ c, (incidentFaces curlᵀ c).card ≤ 3)
    (entryBound : ∀ c e, curl c e ≠ 0 →
      |curl c e * (mean c - midpoint e)| ≤ cellBound c) :
    (∑ e, (cutoffRow curl mean midpoint e) ^ 2) ≤ 6 * ∑ c, (cellBound c) ^ 2 := by
  classical
  have bound (e : Edge) : (cutoffRow curl mean midpoint e) ^ 2 ≤
      2 * ∑ c ∈ incidentFaces curl e, (cellBound c) ^ 2 := by
    rw [cutoffRow_eq_incident_sum]
    let terms (c : Cell) := curl c e * (mean c - midpoint e)
    calc
      _ ≤ ((incidentFaces curl e).card : ℝ) *
          ∑ c ∈ incidentFaces curl e, (terms c) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 2 * ∑ c ∈ incidentFaces curl e, (terms c) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast faceCard e)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc => ?_) (by norm_num)
        have oneTerm := entryBound c e ((mem_incidentFaces curl c e).mp hc)
        rw [← sq_abs (terms c)]
        exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans oneTerm)).mpr oneTerm
  have swap : (∑ e, ∑ c ∈ incidentFaces curl e, (cellBound c) ^ 2) =
      ∑ c, ∑ e ∈ incidentFaces curlᵀ c, (cellBound c) ^ 2 := by
    simp only [incidentFaces, Finset.sum_filter, transpose_apply]
    exact Finset.sum_comm
  calc
    _ ≤ ∑ e, 2 * ∑ c ∈ incidentFaces curl e, (cellBound c) ^ 2 :=
      Finset.sum_le_sum fun e _ => bound e
    _ = 2 * ∑ c, ∑ e ∈ incidentFaces curlᵀ c, (cellBound c) ^ 2 := by
      rw [← Finset.mul_sum, swap]
    _ ≤ 2 * ∑ c, 3 * (cellBound c) ^ 2 := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by norm_num)
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (show ((incidentFaces curlᵀ c).card : ℝ) ≤ 3 by
          exact_mod_cast edgeCard c) (sq_nonneg (cellBound c))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- A face mean minus an edge midpoint depends only on cutoff differences
from the vertex opposite the edge. -/
theorem abs_mean_sub_midpoint_le {x y z span : ℝ}
    (first : |z - x| ≤ span) (second : |z - y| ≤ span) :
    |(x + y + z) / 3 - (x + y) / 2| ≤ span / 3 := by
  rw [show (x + y + z) / 3 - (x + y) / 2 = ((z - x) + (z - y)) / 6 by ring, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ ≤ (|z - x| + |z - y|) / 6 :=
      div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ _ := by linarith only [first, second]

/-- Count-independent normalization when the local deviations scale with
cell diameter and the squared diameters are bounded by cell area. -/
theorem cutoffRow_norm_sq_le_of_area (curl : Matrix Cell Edge ℝ)
    (mean : Cell → ℝ) (midpoint : Edge → ℝ) (diam area : Cell → ℝ)
    (faceCard : ∀ e, (incidentFaces curl e).card ≤ 2)
    (edgeCard : ∀ c, (incidentFaces curlᵀ c).card ≤ 3)
    {lip shape : ℝ}
    (diamBound : ∀ c, (diam c) ^ 2 ≤ shape * area c)
    (entryBound : ∀ c e, curl c e ≠ 0 →
      |curl c e * (mean c - midpoint e)| ≤ lip * diam c / 3) :
    (∑ e, (cutoffRow curl mean midpoint e) ^ 2) ≤
      (2 / 3) * lip ^ 2 * shape * ∑ c, area c := by
  have cell (c : Cell) : (lip * diam c / 3) ^ 2 ≤ lip ^ 2 / 9 * (shape * area c) := calc
    _ = lip ^ 2 / 9 * (diam c) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (diamBound c) (by positivity)
  calc
    _ ≤ 6 * ∑ c, (lip * diam c / 3) ^ 2 :=
      cutoffRow_norm_sq_le curl mean midpoint _ faceCard edgeCard entryBound
    _ ≤ 6 * ∑ c, lip ^ 2 / 9 * (shape * area c) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => cell c) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- A period supported on the tail is bounded in the same coefficient norm. -/
theorem period_sq_le_supported_energy (curl : Matrix Cell Edge ℝ)
    (mean : Cell → ℝ) (midpoint period z : Edge → ℝ)
    (boundary : ∀ e, -(∑ c, curl c e) * midpoint e = period e)
    (closed : curl.mulVec z = 0) (tail : Finset Edge)
    (support : ∀ e ∉ tail, cutoffRow curl mean midpoint e = 0)
    {rowBound : ℝ} (bound : (∑ e, (cutoffRow curl mean midpoint e) ^ 2) ≤ rowBound) :
    (period ⬝ᵥ z) ^ 2 ≤ rowBound * ∑ e ∈ tail, (z e) ^ 2 := by
  rw [← cutoffRow_pairing_of_closed curl mean midpoint period z boundary closed]
  have restrictSum : (cutoffRow curl mean midpoint ⬝ᵥ z) =
      ∑ e ∈ tail, cutoffRow curl mean midpoint e * z e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    rw [support e he, zero_mul]
  rw [restrictSum]
  have restrictNorm : (∑ e ∈ tail, (cutoffRow curl mean midpoint e) ^ 2) ≤ rowBound :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      bound
  exact (Finset.sum_mul_sq_le_sq_mul_sq tail _ _).trans
    (mul_le_mul_of_nonneg_right restrictNorm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

open Max.RemeshingMassProjectionTail (coCell reach)
open Max.RemeshingMassChebyshevTail (rate rate_pos rate_lt_one copied_tail_le)
open Max.RemeshingMassTailGeometry
  (CoCellGeometry edge_not_mem_reach_of_geometric_observer exists_geometric_scale_index)

/-- Exact closedness lets a single block tail bound control the signed period. -/
theorem period_sq_le_chebyshev_tail (curl : Matrix Cell Edge ℝ)
    (mean : Cell → ℝ) (midpoint period z : Edge → ℝ)
    (boundary : ∀ e, -(∑ c, curl c e) * midpoint e = period e)
    (closed : curl.mulVec z = 0)
    {rowBound : ℝ} (bound : (∑ e, (cutoffRow curl mean midpoint e) ^ 2) ≤ rowBound)
    {M : Matrix Edge Edge ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    {adj : Edge → Edge → Prop} {seed : Set Edge}
    (sparse : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0)
    (load : ∀ i ∉ seed, M.mulVec z i = 0) (n : ℕ)
    (outside : ∀ e, cutoffRow curl mean midpoint e ≠ 0 → e ∉ reach adj seed n) :
    (period ⬝ᵥ z) ^ 2 ≤ rowBound * (4 * rate a b ^ (2 * (n + 1)) * ∑ i, (z i) ^ 2) := by
  classical
  let tail := Finset.univ.filter fun e => cutoffRow curl mean midpoint e ≠ 0
  have support (e : Edge) (he : e ∉ tail) : cutoffRow curl mean midpoint e = 0 := by
    by_contra hn
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have tailOutside (e : Edge) (he : e ∈ tail) : e ∉ reach adj seed n :=
    outside e (Finset.mem_filter.mp he).2
  have rowNonneg : 0 ≤ rowBound := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans bound
  exact (period_sq_le_supported_energy curl mean midpoint period z boundary closed tail support
    bound).trans (mul_le_mul_of_nonneg_left
      (copied_tail_le ha hab symmetric lower upper sparse z load n tail tailOutside) rowNonneg)

/-- A distant cutoff transition converts the graph bound into a physical power.
The carrier comparison is needed only to exclude the observation edges from reach. -/
theorem period_sq_le_geometric_tail {X : Type*} [MetricSpace X]
    {incident : Cell → Edge → Prop} {edgeCarrier : Edge → Set X} {faceCarrier : Cell → Set X}
    {seed : Set Edge} {m : X} {t Λ R : ℝ} (t_pos : 0 < t) (growth_one : 1 < Λ) (R_pos : 0 < R)
    (geometry : CoCellGeometry incident edgeCarrier Λ)
    (source : ∀ i ∈ seed, Metric.diam (edgeCarrier i) ≤ t ∧ ∀ x ∈ edgeCarrier i, dist x m ≤ t)
    (face_geometry : ∀ ⦃c i⦄, incident c i → edgeCarrier i ⊆ faceCarrier c ∧
      Bornology.IsBounded (faceCarrier c) ∧
      Metric.diam (faceCarrier c) ≤ Λ * Metric.diam (edgeCarrier i))
    (curl : Matrix Cell Edge ℝ) (mean : Cell → ℝ) (midpoint period z : Edge → ℝ)
    (boundary : ∀ e, -(∑ c, curl c e) * midpoint e = period e)
    (closed : curl.mulVec z = 0)
    {rowBound : ℝ} (bound : (∑ e, (cutoffRow curl mean midpoint e) ^ 2) ≤ rowBound)
    (observer : ∀ e, cutoffRow curl mean midpoint e ≠ 0 →
      ∃ c, incident c e ∧ ∃ x ∈ faceCarrier c, R ≤ dist x m)
    {M : Matrix Edge Edge ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    (sparse : ∀ i j, i ≠ j → ¬ coCell incident j i → M i j = 0)
    (load : ∀ i ∉ seed, M.mulVec z i = 0) :
    (period ⬝ᵥ z) ^ 2 ≤ rowBound * (4 * (Λ ^ 2 / (Λ - 1) * t / R) ^
      (-Real.log (rate a b ^ 2) / Real.log Λ) * ∑ i, (z i) ^ 2) := by
  have q_pos := rate_pos ha hab
  obtain ⟨k, clear, power⟩ := exists_geometric_scale_index t_pos growth_one R_pos
    (pow_pos q_pos 2) (pow_le_one₀ q_pos.le (rate_lt_one (a := a) (b := b)).le)
  have rowNonneg : 0 ≤ rowBound := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans bound
  have zNonneg : 0 ≤ ∑ i, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have tailBound : (period ⬝ᵥ z) ^ 2 ≤ rowBound * (4 * (rate a b ^ 2) ^ k * ∑ i, (z i) ^ 2) := by
    cases k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (period_sq_le_supported_energy curl mean midpoint period z boundary closed Finset.univ
        (by simp) bound).trans (mul_le_mul_of_nonneg_left (by linarith only [zNonneg]) rowNonneg)
    | succ n =>
      rw [← pow_mul]
      apply period_sq_le_chebyshev_tail curl mean midpoint period z boundary closed bound
        ha hab symmetric lower upper sparse load n
      intro e he
      exact edge_not_mem_reach_of_geometric_observer t_pos.le growth_one geometry source
        face_geometry (clear n rfl) (observer e he)
  exact tailBound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power (by norm_num)) zNonneg) rowNonneg)

end Max.RemeshingPeriodObservation

/-- info: 'Max.RemeshingPeriodObservation.cutoffRow_pairing_of_closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPeriodObservation.cutoffRow_pairing_of_closed

/-- info: 'Max.RemeshingPeriodObservation.cutoffRow_norm_sq_le_of_area' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPeriodObservation.cutoffRow_norm_sq_le_of_area

/-- info: 'Max.RemeshingPeriodObservation.period_sq_le_geometric_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPeriodObservation.period_sq_le_geometric_tail
