import Max.BackwardEuler.AttenuatedAnchorInradius
import Max.BackwardEuler.AttenuatedRationalRows
import Max.BackwardEuler.AttenuatedQuadraticTangentConverse

/-! # Exact polygon rows from a larger-radius real cloud -/

namespace Max.AttenuatedRationalSynthesis

noncomputable section
set_option autoImplicit false

open AttenuatedPolygonCertificate (ExactReplay ExactRow Vertex anchor damping transform)
open AttenuatedRotationReset (rowAdvance)
open AttenuatedRationalMargin (complexOfVertex complexOfVertex_transform roundedEncoding roundedVertex)
open NeutralQuadraticEnvelope (generator)
open scoped Matrix

private theorem damping_half {b : ℕ} (hb : 0 < b) : (1 / 2 : ℚ) ≤ damping b := by
  have power : (2 : ℚ) ^ 1 ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have inverse : (1 : ℚ) / 2 ^ b ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ) ^ b)).mpr
    rw [pow_one] at power
    linarith
  unfold damping
  linarith

/-- Strict radial slack gives exact sparse replay at the same list length. The
coordinate bit bound counts the common grid denominator before reduction. -/
theorem exists_sparse_replay_of_larger_radius {m b : ℕ} (hb : 0 < b) (x : Fin m → ℂ)
    (anchorIndex : Fin m) {r : ℝ} (slack : (damping b : ℝ) < r)
    (disk : ∀ i, ‖x i‖ ≤ 1 / 4) (anchored : x anchorIndex = 1 / 4)
    (stable : Set.MapsTo (rowAdvance r) (convexHull ℝ (Set.range x)) (convexHull ℝ (Set.range x))) :
    ∃ N : ℕ, 0 < N ∧
      (N : ℝ) ≤ (1 + (damping b : ℝ)) / (2 * ((1 - (damping b : ℝ) / r) * (1 / 320))) + 1 ∧
      (∀ i, let v := roundedEncoding N (x i)
        v.1.Bounded (4 * N).size ∧ v.2.Bounded (4 * N).size) ∧
      let y (i : Fin m) := roundedVertex N (x i)
      let vertices := Array.ofFn y
      ExactReplay vertices b ∧ ∀ i, ∃ terms : List (ℚ × Vertex),
        0 < terms.length ∧ terms.length ≤ 3 ∧ ExactRow vertices (transform (damping b) (y i)) terms := by
  have half : (1 / 2 : ℝ) ≤ (damping b : ℝ) := by
    have cast : ((1 / 2 : ℚ) : ℝ) ≤ (damping b : ℝ) := Rat.cast_le.mpr (damping_half hb)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using cast
  have center := AttenuatedAnchorInradius.closedBall_subset_of_anchor_orbit
    (convex_convexHull ℝ (Set.range x)) (half.trans slack.le)
    (subset_convexHull ℝ _ ⟨anchorIndex, anchored⟩) stable
  obtain ⟨N, positive, size, widths, roundedDisk, roundedAnchor, closed⟩ :=
    AttenuatedRationalMargin.exists_rounded_invariant_cloud x anchorIndex
      (by linarith) slack (by norm_num) disk anchored center stable
  let y (i : Fin m) := roundedVertex N (x i)
  have row (i : Fin m) := AttenuatedRationalRows.exists_exact_row y (transform (damping b) (y i)) (by
    rw [complexOfVertex_transform]
    exact closed (subset_convexHull ℝ _ ⟨i, rfl⟩))
  refine ⟨N, positive, size, widths, ⟨?_, ?_, ?_⟩, row⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hv
    exact roundedDisk i
  · exact Array.mem_ofFn.mpr ⟨anchorIndex, roundedAnchor⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hv
    obtain ⟨terms, _, _, exactRow⟩ := row i
    exact ⟨terms, exactRow⟩

/-- A larger-radius eigenvalue of an order-`m` real stochastic matrix supplies
exact sparse rational rows at that same stored size. -/
theorem exists_sparse_replay_of_larger_eigenvalue {m b : ℕ} (hm : 0 < m) (hb : 0 < b) {r : ℝ}
    (slack : (damping b : ℝ) < r) (Q : Matrix (Fin m) (Fin m) ℝ)
    (stochastic : Q ∈ Matrix.colStochastic ℝ _) (eigen :
      Module.End.HasEigenvalue (Q.map Complex.ofRealHom).vecMulLinear ((r : ℂ) * star (generator : ℂ))) :
    ∃ vertices : Array Vertex, vertices.size = m ∧ ExactReplay vertices b ∧
      ∀ v ∈ vertices, ∃ terms : List (ℚ × Vertex),
        0 < terms.length ∧ terms.length ≤ 3 ∧ ExactRow vertices (transform (damping b) v) terms := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, ⟨a, anchorEq⟩, disk, stable⟩ :=
    AttenuatedQuadraticTangent.anchored_cloud_of_stochastic_eigenvalue Q stochastic eigen
  obtain ⟨N, _, _, _, replay, rows⟩ := exists_sparse_replay_of_larger_radius hb x a slack disk anchorEq stable
  let vertices := Array.ofFn fun i => roundedVertex N (x i)
  refine ⟨vertices, Array.size_ofFn, replay, ?_⟩
  intro v hv
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hv
  exact rows i

end
end Max.AttenuatedRationalSynthesis

/-- info: 'Max.AttenuatedRationalSynthesis.exists_sparse_replay_of_larger_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalSynthesis.exists_sparse_replay_of_larger_radius

/-- info: 'Max.AttenuatedRationalSynthesis.exists_sparse_replay_of_larger_eigenvalue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRationalSynthesis.exists_sparse_replay_of_larger_eigenvalue
