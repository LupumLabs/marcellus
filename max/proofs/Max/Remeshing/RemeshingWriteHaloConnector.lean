import Max.Remeshing.RemeshingHaloConnector
import Max.Remeshing.RemeshingMassProjectionTail
import Max.Remeshing.RemeshingWriteHaloBudget

/-! From a localized mass solve and a buffered connector to a physical gain budget. -/

namespace Max.RemeshingWriteHaloConnector

open LinearMap (BilinForm IsAdjointPair)
open RemeshingHaloConnector (Geometry)
open RemeshingMassProjectionTail (coCell faceAdjacent reach seedEdges)
open RemeshingWriteHalo
open RemeshingWriteHaloBudget (Admissible)
open scoped BigOperators

set_option autoImplicit false

variable {Edge Face : Type*}

/-- An unchanged edge copies if any incident coarse face is outside the halo. -/
noncomputable def copyMask (incident : Face → Edge → Prop) (seed : Set Face)
    (unchanged : Finset Edge) (r : ℕ) : Finset Edge := by
  classical
  exact unchanged.filter fun e => ∃ f, incident f e ∧ f ∉ reach (faceAdjacent incident) seed r

@[simp] theorem mem_copyMask {incident : Face → Edge → Prop} {seed : Set Face}
    {unchanged : Finset Edge} {r : ℕ} {e : Edge} :
    e ∈ copyMask incident seed unchanged r ↔
      e ∈ unchanged ∧ ∃ f, incident f e ∧ f ∉ reach (faceAdjacent incident) seed r := by
  classical
  simp only [copyMask, Finset.mem_filter]

variable {K Vertex D : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype Edge] [AddCommGroup D] [Module K D]

/-- Mass and assembled right-hand side on the original oriented edge coordinates. -/
structure LocalProjection (Mc : BilinForm K (Edge → K)) (Q : D →ₗ[K] (Edge → K))
    (incident : Face → Edge → Prop) (seed : Set Face) (a b : K) where
  matrix : Matrix Edge Edge K
  energy : ∀ x, Mc x x = dotProduct x (matrix.mulVec x)
  symmetric : matrix.IsSymm
  positive : 0 < a
  ordered : a ≤ b
  lower : ∀ x, a * (∑ e, (x e) ^ 2) ≤ Mc x x
  upper : ∀ x, Mc x x ≤ b * ∑ e, (x e) ^ 2
  sparse : ∀ i j, i ≠ j → ¬ coCell incident j i → matrix i j = 0
  load : ∀ d i, i ∉ seedEdges incident seed → matrix.mulVec (Q d) i = 0

variable {Mc : BilinForm K (Edge → K)} {Q : D →ₗ[K] (Edge → K)}
  {incident : Face → Edge → Prop} {seed : Set Face} {a b : K}

theorem LocalProjection.tail (locality : LocalProjection Mc Q incident seed a b) (d : D)
    (r : ℕ) (rows : Finset Edge)
    (outside : ∀ e ∈ rows, ∃ f, incident f e ∧ f ∉ reach (faceAdjacent incident) seed r) :
    ∑ e ∈ rows, (Q d e) ^ 2 ≤ (1 - a / b) ^ r * ∑ e, (Q d e) ^ 2 :=
  RemeshingMassProjectionTail.face_copied_tail_le locality.positive locality.ordered
    locality.symmetric (fun x => locality.energy x ▸ locality.lower x)
    (fun x => locality.energy x ▸ locality.upper x) incident seed locality.sparse
    (Q d) (locality.load d) r rows outside

variable {Fine Curl : Type*} [AddCommGroup Fine] [Module K Fine]
  [AddCommGroup Curl] [Module K Curl] [Fintype Vertex]
  {Mf : BilinForm K Fine} {I : (Edge → K) →ₗ[K] Fine}
  {A P : Fine →ₗ[K] (Edge → K)} {detail : D →ₗ[K] Fine} {F : Fine →ₗ[K] D}
  {curl : (Edge → K) →ₗ[K] Curl}

/-- A wider connector tail may pay for the interface while the original mask fixes
the exact copy equations. Both tails are bounded for every combination of details. -/
theorem writes_of_buffered_connector (mass : NestedMass Mc Mf I)
    (coordinates : DetailCoordinates I A detail F) (adjoint : IsAdjointPair Mc Mf I P)
    (locality : LocalProjection Mc (P.comp detail) incident seed a b)
    (G : Geometry Vertex Edge) (potential : D →ₗ[K] (Vertex → K))
    (projected : (G.gradient K).comp potential = P.comp detail)
    (closed : curl.comp (G.gradient K) = 0)
    {r s Δ μ : ℕ} {P₂ H₀ : K} (P_nonneg : 0 ≤ P₂) (H_nonneg : 0 ≤ H₀)
    (amplitude : ∀ d, Mc (P (detail d)) (P (detail d)) ≤ H₀ * detailSchur Mf I P detail d d)
    (degree : ∀ v, G.eligibleDegree v ≤ Δ)
    (edges : G.Component → Finset Edge) (tail : Finset Edge)
    (localBound : G.ConnectorBound K edges P₂) (inside : ∀ j, edges j ⊆ tail)
    (overlap : ∀ e ∈ tail, G.multiplicity edges e ≤ μ)
    (unchanged : Finset Edge) (mask : G.copied = copyMask incident seed unchanged r)
    (tailOutside : ∀ e ∈ tail, ∃ f, incident f e ∧ f ∉ reach (faceAdjacent incident) seed s) :
    let T := P.comp detail + (G.lift K).comp potential
    let R := A + T.comp F
    let θ := 1 - a / b
    let ε := b / a * (θ ^ r + 2 * (Δ : K) * P₂ * (μ : K) * θ ^ s) * H₀
    Admissible I A curl (G.copyRows K) R ∧ ∀ x, Mc (R x) (R x) ≤ (1 + ε) * Mf x x := by
  dsimp only
  let L := (G.lift K).comp potential
  let θ := 1 - a / b
  let penalty := 2 * (Δ : K) * P₂ * (μ : K)
  let factor := θ ^ r + penalty * θ ^ s
  have b_pos := locality.positive.trans_le locality.ordered
  have θ_nonneg : 0 ≤ θ := sub_nonneg.mpr ((div_le_one b_pos).mpr locality.ordered)
  have penalty_nonneg : 0 ≤ penalty := by dsimp [penalty]; positivity
  have factor_nonneg : 0 ≤ factor := by dsimp [factor]; positivity
  have globalCurl : curl.comp (P.comp detail) = 0 := by
    rw [← projected, ← LinearMap.comp_assoc, closed, LinearMap.zero_comp]
  have liftClosed : curl.comp L = 0 := by
    rw [show L = (G.lift K).comp potential from rfl, ← LinearMap.comp_assoc,
      G.closed_lift K curl closed, LinearMap.zero_comp]
  have liftCopies : (G.copyRows K).comp L = -((G.copyRows K).comp (P.comp detail)) := by
    change (G.copyRows K).comp ((G.lift K).comp potential) = _
    rw [← LinearMap.comp_assoc, G.copies_lift, LinearMap.neg_comp, LinearMap.comp_assoc, projected]
  have copies : (G.copyRows K).comp (P.comp detail + L) = 0 := by
    rw [LinearMap.comp_add, liftCopies, add_neg_cancel]
  refine RemeshingWriteHaloBudget.writes_certify mass coordinates adjoint globalCurl
    (P.comp detail + L) (by rw [LinearMap.comp_add, globalCurl, liftClosed, add_zero]) copies
    (show 0 ≤ b / a * factor * H₀ by
      exact mul_nonneg (mul_nonneg (div_nonneg b_pos.le locality.positive.le) factor_nonneg) H_nonneg) ?_
  intro d
  rw [add_sub_cancel_left]
  let q := (P.comp detail) d
  have exactGradient : G.gradient K (potential d) = q := LinearMap.congr_fun projected d
  have liftBound := G.lift_energy_buffered K degree edges tail P_nonneg localBound inside overlap (potential d)
  rw [exactGradient] at liftBound
  have copiedOutside (e : Edge) (copied : e ∈ G.copied) :=
    (mem_copyMask.mp (mask ▸ copied)).2
  have copiedBound := locality.tail d r G.copied copiedOutside
  have tailBound := locality.tail d s tail tailOutside
  have wholeBound : ∑ e, (L d e) ^ 2 ≤ factor * ∑ e, (q e) ^ 2 := calc
    _ ≤ (∑ e ∈ G.copied, (q e) ^ 2) + penalty * ∑ e ∈ tail, (q e) ^ 2 := liftBound
    _ ≤ θ ^ r * (∑ e, (q e) ^ 2) + penalty * (θ ^ s * ∑ e, (q e) ^ 2) :=
      add_le_add copiedBound (mul_le_mul_of_nonneg_left tailBound penalty_nonneg)
    _ = _ := by dsimp only [factor]; ring
  have qBound : ∑ e, (q e) ^ 2 ≤ H₀ * detailSchur Mf I P detail d d / a :=
    (le_div_iff₀ locality.positive).mpr (by
      rw [mul_comm]
      exact (locality.lower q).trans (amplitude d))
  calc
    Mc (L d) (L d) ≤ b * ∑ e, (L d e) ^ 2 := locality.upper (L d)
    _ ≤ b * (factor * ∑ e, (q e) ^ 2) := mul_le_mul_of_nonneg_left wholeBound b_pos.le
    _ ≤ b * (factor * (H₀ * detailSchur Mf I P detail d d / a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qBound factor_nonneg) b_pos.le
    _ = (b / a * factor * H₀) * detailSchur Mf I P detail d d := by ring

end Max.RemeshingWriteHaloConnector

/-- info: 'Max.RemeshingWriteHaloConnector.writes_of_buffered_connector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWriteHaloConnector.writes_of_buffered_connector
