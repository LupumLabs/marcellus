import Mhd.LocalHeat.LocalHeatAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Existence of the finite graph correction

Feasibility suffices to define the unique minimum-energy correction current on a
finite graph. A feasible witness can therefore certify the regional heat of a
supplied current using an exact correction determined by the graph and demand.
-/

namespace Mhd.LocalHeatAdjoint

open Matrix

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : Graph Vertex Edge} {b : Vertex → ℝ}

/-- Every feasible demand has a resistance-gradient correction. -/
theorem Graph.correction_exists (G : Graph Vertex Edge) {x : Edge → ℝ}
    (feasible : G.divergence x = b) : Nonempty (Correction G b) := by
  classical
  let scale : Edge → ℝ := fun e ↦ (Real.sqrt (G.resistance e))⁻¹
  let D : Matrix Edge Edge ℝ := diagonal scale
  let A : Matrix Vertex Edge ℝ := G.incidence * D
  let L := A.toEuclideanLin
  have unscale : D *ᵥ WithLp.ofLp (G.toEnergySpace x) = x := by
    funext e
    change (diagonal scale *ᵥ WithLp.ofLp (G.toEnergySpace x)) e = x e
    rw [mulVec_diagonal]
    change (Real.sqrt (G.resistance e))⁻¹ * (Real.sqrt (G.resistance e) * x e) = x e
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (G.resistance_pos e)).ne', one_mul]
  have inRange : (WithLp.toLp 2 b : EuclideanSpace ℝ Vertex) ∈ L.range := by
    refine LinearMap.mem_range.mpr ⟨G.toEnergySpace x, ?_⟩
    change WithLp.toLp 2 ((G.incidence * D) *ᵥ WithLp.ofLp (G.toEnergySpace x)) = WithLp.toLp 2 b
    rw [← mulVec_mulVec, unscale]
    exact congrArg (WithLp.toLp 2) feasible
  rw [← L.range_self_comp_adjoint] at inRange
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp inRange
  have adjoint_eq : L.adjoint = (Aᵀ).toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      A.toEuclideanLin_conjTranspose_eq_adjoint.symm
  have projected : A *ᵥ (Aᵀ *ᵥ WithLp.ofLp p) = b := by
    rw [LinearMap.comp_apply, adjoint_eq] at hp
    exact congrArg WithLp.ofLp hp
  have transpose_eq : Aᵀ = D * G.incidenceᵀ := by
    change (G.incidence * diagonal scale)ᵀ = D * G.incidenceᵀ
    rw [transpose_mul, diagonal_transpose]
  have gradient_eq : D *ᵥ (Aᵀ *ᵥ WithLp.ofLp p) = G.gradient (WithLp.ofLp p) := by
    rw [transpose_eq, ← mulVec_mulVec]
    funext e
    change (diagonal scale *ᵥ (diagonal scale *ᵥ (G.incidenceᵀ *ᵥ WithLp.ofLp p))) e =
      (G.incidenceᵀ *ᵥ WithLp.ofLp p) e / G.resistance e
    simp only [mulVec_diagonal, scale]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (G.resistance_pos e).le, inv_mul_eq_div]
  refine ⟨⟨WithLp.ofLp p, ?_⟩⟩
  change G.incidence *ᵥ G.gradient (WithLp.ofLp p) = b
  rw [← gradient_eq, mulVec_mulVec]
  exact projected

theorem Correction.current_unique (c₁ c₂ : Correction G b) : c₁.current = c₂.current :=
  c₂.eq_of_minimal_energy c₁.current_feasible (c₁.minimizes c₂.current_feasible)

/-- Choose an exact correction for any feasible flow on the graph. -/
def Graph.correctionOfFeasible (G : Graph Vertex Edge) {x : Edge → ℝ}
    (feasible : G.divergence x = b) : Correction G b :=
  Classical.choice (G.correction_exists feasible)

/-- The reference correction is chosen using the witness's feasibility. -/
def Witness.exactCorrection (w : Witness G b) : Correction G b :=
  G.correctionOfFeasible w.feasible

/-- The chosen correction depends only on the graph and demand. -/
theorem Witness.exactCorrection_eq (w z : Witness G b) :
    w.exactCorrection = z.exactCorrection := rfl

/-- Any witnesses for the same demand give the same reference current. -/
theorem Witness.exactCorrection_current_eq (w z : Witness G b) :
    w.exactCorrection.current = z.exactCorrection.current :=
  congrArg Correction.current (w.exactCorrection_eq z)

/-- A witness for the supplied current's own incidence yields a conserved reference current. -/
theorem Witness.corrected_current_conserved (j : Edge → ℝ) (w : Witness G (G.divergence j)) :
    G.divergence (j - w.exactCorrection.current) = 0 := by
  rw [w.exactCorrection.corrected_divergence, sub_self]

/-- One feasible witness encloses the corrected heat using its midpoint. -/
theorem Witness.certified_midpoint_heat_interval (w : Witness G b) (weight j : Edge → ℝ)
    {duration cap : ℝ} (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (capBound : ∀ e, weight e ≤ cap) :
    let q := G.regionHeat weight duration (j - w.midpoint)
    let W := duration * cap * w.gapSq / 4
    G.regionHeat weight duration (j - w.exactCorrection.current) ∈
      Set.Icc ((max 0 (Real.sqrt q - Real.sqrt W)) ^ 2) ((Real.sqrt q + Real.sqrt W) ^ 2) :=
  w.midpoint_heat_interval w.exactCorrection weight j time nonneg capBound

/-- Regional heat of the corrected current is enclosed using two feasible witnesses. -/
theorem Witness.certified_regional_heat_interval (w : Witness G b) (weight j : Edge → ℝ)
    (z : Witness G (G.aggregateLoad weight (j - w.gradient)))
    {duration cap : ℝ} (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (capNonneg : 0 ≤ cap) (capBound : ∀ e, weight e ≤ cap) :
    let i₀ := j - w.gradient
    let center := w.residual.signedCenter z
    let radius := Real.sqrt (w.gapSq * z.gapSq) / 2
    G.regionHeat weight duration (j - w.exactCorrection.current) ∈
      Set.Icc (max 0 (G.regionHeat weight duration i₀ - 2 * duration * (center + radius)))
        (G.regionHeat weight duration i₀ - 2 * duration * (center - radius) + duration * cap * w.gapSq) :=
  w.regional_heat_interval w.exactCorrection weight j z z.exactCorrection time nonneg
    (w.regional_remainder_le w.exactCorrection weight time capNonneg capBound)

/-- Compare the midpoint upper endpoint using a signed margin and its square. -/
theorem midpoint_upper_test_iff {q W upper : ℝ} (hq : 0 ≤ q) (hW : 0 ≤ W) :
    (Real.sqrt q + Real.sqrt W)^2 ≤ upper ↔
      q + W ≤ upper ∧ 4 * q * W ≤ (upper - q - W)^2 := by
  have cross : 0 ≤ 2 * Real.sqrt q * Real.sqrt W := by positivity
  have crossSq : (2 * Real.sqrt q * Real.sqrt W)^2 = 4 * q * W := by
    calc
      _ = 4 * (Real.sqrt q)^2 * (Real.sqrt W)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hq, Real.sq_sqrt hW]
  have expand : (Real.sqrt q + Real.sqrt W)^2 = q + W + 2 * Real.sqrt q * Real.sqrt W := by
    nlinarith only [Real.sq_sqrt hq, Real.sq_sqrt hW]
  rw [expand]
  constructor
  · intro h
    have margin : 2 * Real.sqrt q * Real.sqrt W ≤ upper - q - W := by linarith
    have squared := (sq_le_sq₀ cross (cross.trans margin)).mpr margin
    exact ⟨by linarith, crossSq ▸ squared⟩
  · rintro ⟨sumBound, productBound⟩
    have margin : 0 ≤ upper - q - W := by linarith
    have difference := (sq_le_sq₀ cross margin).mp (crossSq.symm ▸ productBound)
    linarith

/-- A positive lower threshold can use the same comparison with exchanged terms. -/
theorem midpoint_positive_lower_test_iff {q W lower : ℝ}
    (hq : 0 ≤ q) (hW : 0 ≤ W) (positive : 0 < lower) :
    lower ≤ (max 0 (Real.sqrt q - Real.sqrt W))^2 ↔
      W + lower ≤ q ∧ 4 * W * lower ≤ (q - W - lower)^2 := by
  calc
    _ ↔ Real.sqrt lower ≤ max 0 (Real.sqrt q - Real.sqrt W) := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (le_max_left _ _), Real.sq_sqrt positive.le]
    _ ↔ Real.sqrt W + Real.sqrt lower ≤ Real.sqrt q := by
      constructor
      · intro h
        have diff := (le_max_iff.mp h).resolve_left (not_le_of_gt (Real.sqrt_pos.2 positive))
        linarith
      · intro h
        apply le_max_of_le_right
        linarith
    _ ↔ _ := by
      rw [← sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
        Real.sq_sqrt hq, midpoint_upper_test_iff hW positive.le]

/-- Squaring without checking the margin sign can accept a zero upper limit. -/
theorem squared_margin_alone_false_acceptance :
    4 * (1 : ℝ) * 1 ≤ (0 - 1 - 1)^2 ∧ ¬ (Real.sqrt 1 + Real.sqrt 1)^2 ≤ 0 := by
  norm_num

/-- info: 'Mhd.LocalHeatAdjoint.Graph.correction_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.correction_exists

/-- info: 'Mhd.LocalHeatAdjoint.Correction.current_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Correction.current_unique

/-- info: 'Mhd.LocalHeatAdjoint.Witness.exactCorrection_current_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.exactCorrection_current_eq

/-- info: 'Mhd.LocalHeatAdjoint.Witness.certified_midpoint_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.certified_midpoint_heat_interval

/-- info: 'Mhd.LocalHeatAdjoint.Witness.certified_regional_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.certified_regional_heat_interval

/-- info: 'Mhd.LocalHeatAdjoint.midpoint_upper_test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_upper_test_iff

/-- info: 'Mhd.LocalHeatAdjoint.midpoint_positive_lower_test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_positive_lower_test_iff

end

end Mhd.LocalHeatAdjoint
