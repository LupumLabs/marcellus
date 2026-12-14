import Mhd.Joule.SingleCurrentEvidence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complementary energy and regional adjoints on a finite graph

The incidence convention is head minus tail. An exact correction is a feasible
resistance gradient. All witnesses and bounds concern the same frozen graph.
-/

namespace Mhd.LocalHeatAdjoint

open Matrix
open scoped InnerProductSpace

noncomputable section

structure Graph (Vertex Edge : Type*) where
  tail : Edge → Vertex
  head : Edge → Vertex
  resistance : Edge → ℝ
  resistance_pos : ∀ e, 0 < resistance e

variable {Vertex Edge : Type*} [Fintype Edge]

namespace Graph

variable (G : Graph Vertex Edge)

def ofFaces {Owner : Type*} (faces : Edge → SingleCurrentEvidence.Face Vertex Owner) :
    Graph Vertex Edge where
  tail e := (faces e).tail
  head e := (faces e).head
  resistance e := (faces e).resistance.val
  resistance_pos e := (faces e).resistance.property

/-- Both contributions of a loop occur in the same row. -/
def incidence : Matrix Vertex Edge ℝ := by
  classical
  exact fun v e ↦ (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

def divergence (x : Edge → ℝ) : Vertex → ℝ := G.incidence *ᵥ x

theorem ofFaces_divergence {Owner : Type*} [DecidableEq Vertex]
    (faces : Edge → SingleCurrentEvidence.Face Vertex Owner) (x : Edge → ℝ) :
    (ofFaces faces).divergence x = SingleCurrentEvidence.netInflow faces x := by
  funext v
  unfold divergence SingleCurrentEvidence.netInflow mulVec dotProduct
  apply Finset.sum_congr rfl
  intro e _
  by_cases head : (faces e).head = v <;> by_cases tail : (faces e).tail = v <;>
    simp [incidence, ofFaces, head, tail]

def gradient [Fintype Vertex] (potential : Vertex → ℝ) : Edge → ℝ :=
  fun e ↦ (G.incidenceᵀ *ᵥ potential) e / G.resistance e

def energyPair (x y : Edge → ℝ) : ℝ := ∑ e, G.resistance e * x e * y e

def energy (x : Edge → ℝ) : ℝ := G.energyPair x x

private def diagonalScale (scale : Edge → ℝ) : (Edge → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Edge where
  toFun x := WithLp.toLp 2 (fun e ↦ scale e * x e)
  map_add' x y := by
    rw [← WithLp.toLp_add]
    congr 1
    funext e
    simp only [Pi.add_apply, mul_add]
  map_smul' a x := by
    change WithLp.toLp 2 (fun e ↦ scale e * (a * x e)) =
      WithLp.toLp 2 (fun e ↦ a * (scale e * x e))
    congr 1
    funext e
    ring

private theorem diagonalScale_inner (scale x y : Edge → ℝ) :
    ⟪diagonalScale scale x, diagonalScale scale y⟫_ℝ = ∑ e, scale e ^ 2 * x e * y e := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  change (scale e * y e) * (scale e * x e) = scale e ^ 2 * x e * y e
  ring

def toEnergySpace : (Edge → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Edge :=
  diagonalScale fun e ↦ Real.sqrt (G.resistance e)

theorem energyPair_eq_inner (x y : Edge → ℝ) :
    G.energyPair x y = ⟪G.toEnergySpace x, G.toEnergySpace y⟫_ℝ := by
  rw [energyPair, toEnergySpace, diagonalScale_inner]
  apply Finset.sum_congr rfl
  intro e _
  rw [Real.sq_sqrt (G.resistance_pos e).le]

theorem energy_eq_norm_sq (x : Edge → ℝ) : G.energy x = ‖G.toEnergySpace x‖ ^ 2 := by
  rw [energy, G.energyPair_eq_inner, real_inner_self_eq_norm_sq]

theorem energy_nonneg (x : Edge → ℝ) : 0 ≤ G.energy x := by
  rw [G.energy_eq_norm_sq]
  exact sq_nonneg _

theorem energy_eq_zero_iff (x : Edge → ℝ) : G.energy x = 0 ↔ x = 0 := by
  rw [G.energy_eq_norm_sq, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero]
  refine ⟨?_, fun h ↦ by rw [h, map_zero]⟩
  intro h
  funext e
  have scaled := congrArg (fun u : EuclideanSpace ℝ Edge ↦ u e) h
  change Real.sqrt (G.resistance e) * x e = 0 at scaled
  exact (mul_eq_zero.mp scaled).resolve_left (Real.sqrt_pos.2 (G.resistance_pos e)).ne'

theorem energyPair_comm (x y : Edge → ℝ) : G.energyPair x y = G.energyPair y x := by
  simp only [G.energyPair_eq_inner, real_inner_comm]

theorem energyPair_sub_left (x y z : Edge → ℝ) :
    G.energyPair (x - y) z = G.energyPair x z - G.energyPair y z := by
  simp only [G.energyPair_eq_inner, map_sub, inner_sub_left]

theorem energyPair_sub_right (x y z : Edge → ℝ) :
    G.energyPair x (y - z) = G.energyPair x y - G.energyPair x z := by
  simp only [G.energyPair_eq_inner, map_sub, inner_sub_right]

theorem divergence_sub (x y : Edge → ℝ) : G.divergence (x - y) =
    G.divergence x - G.divergence y := mulVec_sub ..

omit [Fintype Edge] in
theorem gradient_sub [Fintype Vertex] (p q : Vertex → ℝ) :
    G.gradient (p - q) = G.gradient p - G.gradient q := by
  funext e
  simp only [gradient, mulVec_sub, Pi.sub_apply, sub_div]

omit [Fintype Edge] in
@[simp] theorem gradient_zero [Fintype Vertex] : G.gradient 0 = 0 := by
  funext e
  simp [gradient]

theorem sum_divergence [Fintype Vertex] (x : Edge → ℝ) : ∑ v, G.divergence x v = 0 := by
  classical
  simp only [divergence, mulVec, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- Resistance cancels against the inverse diagonal in the gradient. -/
theorem pair_gradient [Fintype Vertex] (x : Edge → ℝ) (potential : Vertex → ℝ) :
    G.energyPair x (G.gradient potential) = G.divergence x ⬝ᵥ potential := by
  rw [divergence, ← vecMul_transpose, ← dotProduct_mulVec]
  apply Finset.sum_congr rfl
  intro e _
  rw [gradient, mul_comm (G.resistance e) (x e), mul_assoc,
    mul_div_cancel₀ _ (G.resistance_pos e).ne']

theorem cycle_orthogonal_gradient [Fintype Vertex] {x : Edge → ℝ} (cycle : G.divergence x = 0)
    (potential : Vertex → ℝ) : G.energyPair x (G.gradient potential) = 0 := by
  rw [G.pair_gradient, cycle, zero_dotProduct]

end Graph

variable [Fintype Vertex] {G : Graph Vertex Edge} {b d : Vertex → ℝ}

/-- Feasibility and the gradient representation characterize the minimum-energy correction. -/
structure Correction (G : Graph Vertex Edge) (b : Vertex → ℝ) where
  potential : Vertex → ℝ
  feasible : G.divergence (G.gradient potential) = b

structure Witness (G : Graph Vertex Edge) (b : Vertex → ℝ) where
  flow : Edge → ℝ
  potential : Vertex → ℝ
  feasible : G.divergence flow = b

def Correction.current (c : Correction G b) : Edge → ℝ := G.gradient c.potential

theorem Correction.current_feasible (c : Correction G b) : G.divergence c.current = b := c.feasible

theorem Correction.corrected_divergence (c : Correction G b) (j : Edge → ℝ) :
    G.divergence (j - c.current) = G.divergence j - b := by
  rw [G.divergence_sub, c.current_feasible]

def Witness.gradient (w : Witness G b) : Edge → ℝ := G.gradient w.potential

def Witness.gapSq (w : Witness G b) : ℝ := G.energy (w.flow - w.gradient)

def Witness.midpoint (w : Witness G b) : Edge → ℝ := (1 / 2 : ℝ) • (w.flow + w.gradient)

theorem Correction.pair_of_feasible (c : Correction G b) (z : Correction G d)
    {x : Edge → ℝ} (feasible : G.divergence x = b) :
    G.energyPair x z.current = G.energyPair c.current z.current := by
  simp only [Correction.current, G.pair_gradient, feasible, c.feasible]

theorem Correction.feasible_energy_gap (c : Correction G b) {x : Edge → ℝ}
    (feasible : G.divergence x = b) : G.energy x - G.energy c.current = G.energy (x - c.current) := by
  have same := c.pair_of_feasible c feasible
  rw [Graph.energyPair_eq_inner, Graph.energyPair_eq_inner, real_inner_self_eq_norm_sq] at same
  simp only [Graph.energy_eq_norm_sq, map_sub, norm_sub_sq_real, same]
  ring

theorem Correction.minimizes (c : Correction G b) {x : Edge → ℝ} (feasible : G.divergence x = b) :
    G.energy c.current ≤ G.energy x := by
  linarith only [c.feasible_energy_gap feasible, G.energy_nonneg (x - c.current)]

theorem Correction.eq_of_minimal_energy (c : Correction G b) {x : Edge → ℝ}
    (feasible : G.divergence x = b) (energy : G.energy x ≤ G.energy c.current) : x = c.current := by
  apply sub_eq_zero.mp
  apply (G.energy_eq_zero_iff _).mp
  rw [← c.feasible_energy_gap feasible, le_antisymm energy (c.minimizes feasible), sub_self]

/-- The resistance gradient remaining after subtracting a trial potential. -/
def Correction.residual (c : Correction G b) (potential : Vertex → ℝ) :
    Correction G (b - G.divergence (G.gradient potential)) where
  potential := c.potential - potential
  feasible := by rw [G.gradient_sub, G.divergence_sub, c.feasible]

@[simp] theorem Correction.residual_current (c : Correction G b) (potential : Vertex → ℝ) :
    (c.residual potential).current = c.current - G.gradient potential := G.gradient_sub ..

def Witness.residual (w : Witness G b) : Witness G (b - G.divergence w.gradient) where
  flow := w.flow - w.gradient
  potential := 0
  feasible := by rw [G.divergence_sub, w.feasible]

@[simp] theorem Witness.residual_gradient (w : Witness G b) : w.residual.gradient = 0 :=
  G.gradient_zero

@[simp] theorem Witness.residual_gapSq (w : Witness G b) : w.residual.gapSq = w.gapSq := by
  unfold gapSq
  rw [w.residual_gradient, sub_zero]
  rfl

private theorem Witness.orthogonal (w : Witness G b) (c : Correction G b) :
    ⟪G.toEnergySpace (w.flow - c.current), G.toEnergySpace (c.current - w.gradient)⟫_ℝ = 0 := by
  rw [← G.energyPair_eq_inner]
  change G.energyPair (w.flow - c.current) (G.gradient c.potential - G.gradient w.potential) = 0
  rw [← G.gradient_sub]
  apply G.cycle_orthogonal_gradient
  rw [G.divergence_sub, w.feasible, c.current_feasible, sub_self]

theorem Witness.gap_identity (w : Witness G b) (c : Correction G b) :
    w.gapSq = G.energy (w.flow - c.current) + G.energy (c.current - w.gradient) := by
  have split : w.flow - w.gradient = (w.flow - c.current) + (c.current - w.gradient) := by abel
  rw [gapSq, split, G.energy_eq_norm_sq, map_add, norm_add_sq_real, w.orthogonal c]
  simp only [G.energy_eq_norm_sq, mul_zero, add_zero]

theorem Witness.midpoint_radius_sq (w : Witness G b) (c : Correction G b) :
    G.energy (c.current - w.midpoint) = w.gapSq / 4 := by
  have split : c.current - w.midpoint =
      (1 / 2 : ℝ) • ((c.current - w.gradient) - (w.flow - c.current)) := by
    funext e
    simp only [midpoint, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [split, G.energy_eq_norm_sq, map_smul, norm_smul, map_sub, mul_pow, norm_sub_sq_real,
    real_inner_comm (G.toEnergySpace (w.flow - c.current)) (G.toEnergySpace (c.current - w.gradient)),
    w.orthogonal c, w.gap_identity c]
  simp only [G.energy_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  ring

def Witness.potentialLower (w : Witness G b) : ℝ :=
  2 * (b ⬝ᵥ w.potential) - G.energy w.gradient

theorem Witness.potential_energy_gap (w : Witness G b) (c : Correction G b) :
    G.energy c.current - w.potentialLower = G.energy (c.current - w.gradient) := by
  have work : G.energyPair c.current w.gradient = b ⬝ᵥ w.potential := by
    rw [Witness.gradient, G.pair_gradient, c.current_feasible]
  simp only [Graph.energy_eq_norm_sq, potentialLower, map_sub, norm_sub_sq_real,
    ← G.energyPair_eq_inner, work]
  ring

theorem Witness.energy_interval (w : Witness G b) (c : Correction G b) :
    G.energy c.current ∈ Set.Icc w.potentialLower (G.energy w.flow) :=
  ⟨by linarith only [w.potential_energy_gap c, G.energy_nonneg (c.current - w.gradient)],
    c.minimizes w.feasible⟩

theorem Witness.gap_eq_energy_interval_width (w : Witness G b) (c : Correction G b) :
    w.gapSq = G.energy w.flow - w.potentialLower := by
  rw [w.gap_identity c, ← c.feasible_energy_gap w.feasible, ← w.potential_energy_gap c]
  ring

private theorem reflected_residue_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t q x y : H) (ht : ⟪t - x, y⟫_ℝ = 0) (hq : ⟪q - y, y⟫_ℝ = 0) :
    |⟪x, y⟫_ℝ - ⟪t, q⟫_ℝ / 2| ≤ Real.sqrt (‖t‖ ^ 2 * ‖q‖ ^ 2) / 2 := by
  have work : ⟪t, y⟫_ℝ = ⟪x, y⟫_ℝ := sub_eq_zero.mp (by simpa only [inner_sub_left] using ht)
  have split : q = (q - y) + y := by abel
  have reflectedSq : ‖y - (q - y)‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (q - y) y, hq]
    conv_rhs => rw [split, norm_add_sq_real, hq]
    ring
  have reflected : ‖y - (q - y)‖ = ‖q‖ := by
    have h := congrArg Real.sqrt reflectedSq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h
  have error : ⟪x, y⟫_ℝ - ⟪t, q⟫_ℝ / 2 = ⟪t, y - (q - y)⟫_ℝ / 2 := by
    simp only [inner_sub_right, work]
    ring
  calc
    _ = |⟪t, y - (q - y)⟫_ℝ| / 2 := by
      rw [error, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    _ ≤ ‖t‖ * ‖y - (q - y)‖ / 2 :=
      div_le_div_of_nonneg_right (abs_real_inner_le_norm ..) (by norm_num)
    _ = _ := by
      rw [reflected, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]

/-- Feasible defect completions `t` and `q` give the signed half-product bound. -/
theorem Correction.half_product_residue (x : Correction G b) (y : Correction G d)
    {t q : Edge → ℝ} (ht : G.divergence t = b) (hq : G.divergence q = d) :
    |G.energyPair x.current y.current - G.energyPair t q / 2| ≤
      Real.sqrt (G.energy t * G.energy q) / 2 := by
  have orthT : ⟪G.toEnergySpace t - G.toEnergySpace x.current, G.toEnergySpace y.current⟫_ℝ = 0 := by
    rw [← map_sub, ← G.energyPair_eq_inner, G.energyPair_sub_left, x.pair_of_feasible y ht, sub_self]
  have orthQ : ⟪G.toEnergySpace q - G.toEnergySpace y.current, G.toEnergySpace y.current⟫_ℝ = 0 := by
    rw [← map_sub, ← G.energyPair_eq_inner, G.energyPair_sub_left, y.pair_of_feasible y hq, sub_self]
  simpa only [G.energyPair_eq_inner, G.energy_eq_norm_sq] using
    reflected_residue_bound (G.toEnergySpace t) (G.toEnergySpace q)
      (G.toEnergySpace x.current) (G.toEnergySpace y.current) orthT orthQ

def Witness.signedCenter (w : Witness G b) (z : Witness G d) : ℝ :=
  (G.energyPair w.flow z.flow + G.energyPair w.flow z.gradient +
    G.energyPair w.gradient z.flow - G.energyPair w.gradient z.gradient) / 2

theorem Witness.signedCenter_error (w : Witness G b) (z : Witness G d)
    (x : Correction G b) (y : Correction G d) :
    G.energyPair x.current y.current - w.signedCenter z =
      G.energyPair (x.current - w.gradient) (y.current - z.gradient) -
        G.energyPair (w.flow - w.gradient) (z.flow - z.gradient) / 2 := by
  have primal : G.energyPair x.current z.gradient = G.energyPair w.flow z.gradient := by
    rw [Witness.gradient, G.pair_gradient, G.pair_gradient, x.current_feasible, w.feasible]
  have adjoint : G.energyPair w.gradient y.current = G.energyPair w.gradient z.flow := by
    rw [G.energyPair_comm w.gradient y.current, G.energyPair_comm w.gradient z.flow,
      Witness.gradient, G.pair_gradient, G.pair_gradient, y.current_feasible, z.feasible]
  simp only [signedCenter, G.energyPair_sub_left, G.energyPair_sub_right, primal, adjoint]
  ring

theorem Witness.half_product_bound (w : Witness G b) (z : Witness G d)
    (x : Correction G b) (y : Correction G d) :
    |G.energyPair x.current y.current - w.signedCenter z| ≤ Real.sqrt (w.gapSq * z.gapSq) / 2 := by
  rw [w.signedCenter_error z x y]
  simpa only [Correction.residual_current, Witness.residual, Witness.gapSq, Witness.gradient] using
    (x.residual w.potential).half_product_residue (y.residual z.potential)
      w.residual.feasible z.residual.feasible

theorem Witness.half_product_interval (w : Witness G b) (z : Witness G d)
    (x : Correction G b) (y : Correction G d) :
    G.energyPair x.current y.current ∈
      Set.Icc (w.signedCenter z - Real.sqrt (w.gapSq * z.gapSq) / 2)
        (w.signedCenter z + Real.sqrt (w.gapSq * z.gapSq) / 2) := by
  obtain ⟨lower, upper⟩ := abs_le.mp (w.half_product_bound z x y)
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

namespace Graph

variable (G) (weight : Edge → ℝ)

def weightedCurrent (x : Edge → ℝ) : Edge → ℝ := fun e ↦ weight e * x e

def regionCross (x y : Edge → ℝ) : ℝ := G.energyPair (weightedCurrent weight x) y

def regionHeat (duration : ℝ) (x : Edge → ℝ) : ℝ := duration * G.regionCross weight x x

omit [Fintype Vertex] in
theorem ofFaces_regionHeat_eq_ownerHeat {Owner : Type*} [DecidableEq Owner]
    (faces : Edge → SingleCurrentEvidence.Face Vertex Owner) (owner : Owner)
    (duration : ℝ) (x : Edge → ℝ) :
    (ofFaces faces).regionHeat (fun e ↦ (faces e).weight owner) duration x =
      SingleCurrentEvidence.ownerHeat faces duration x owner := by
  unfold regionHeat regionCross energyPair weightedCurrent SingleCurrentEvidence.ownerHeat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ofFaces]
  ring

def toRegionHeatSpace (duration : ℝ) : (Edge → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Edge :=
  diagonalScale fun e ↦ Real.sqrt (duration * G.resistance e * weight e)

omit [Fintype Vertex] in
theorem regionHeat_eq_norm_sq {duration : ℝ} (time : 0 ≤ duration)
    (nonneg : ∀ e, 0 ≤ weight e) (x : Edge → ℝ) :
    G.regionHeat weight duration x = ‖G.toRegionHeatSpace weight duration x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toRegionHeatSpace, diagonalScale_inner]
  unfold regionHeat regionCross energyPair weightedCurrent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg time (G.resistance_pos e).le) (nonneg e))]
  ring

def aggregateLoad (i₀ : Edge → ℝ) : Vertex → ℝ := G.divergence (weightedCurrent weight i₀)

theorem aggregateLoad_balanced (i₀ : Edge → ℝ) : ∑ v, G.aggregateLoad weight i₀ v = 0 :=
  G.sum_divergence _

/-- The entire weighted linear term uses the single demand `B D i₀`. -/
theorem aggregate_gradient_pairing (i₀ : Edge → ℝ) (ψ : Vertex → ℝ) :
    G.regionCross weight i₀ (G.gradient ψ) = G.aggregateLoad weight i₀ ⬝ᵥ ψ :=
  G.pair_gradient _ ψ

omit [Fintype Vertex] in
theorem regionHeat_sub (duration : ℝ) (i₀ η : Edge → ℝ) :
    G.regionHeat weight duration (i₀ - η) = G.regionHeat weight duration i₀ -
      2 * duration * G.regionCross weight i₀ η + G.regionHeat weight duration η := by
  unfold regionHeat regionCross energyPair weightedCurrent
  have expand :
      (∑ e, G.resistance e * (weight e * (i₀ - η) e) * (i₀ - η) e) =
        ∑ e, (G.resistance e * (weight e * i₀ e) * i₀ e -
          2 * (G.resistance e * (weight e * i₀ e) * η e) +
          G.resistance e * (weight e * η e) * η e) := by
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.sub_apply]
    ring
  rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

omit [Fintype Vertex] in
theorem regionHeat_nonneg {duration : ℝ} (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (x : Edge → ℝ) : 0 ≤ G.regionHeat weight duration x := by
  rw [G.regionHeat_eq_norm_sq weight time nonneg]
  exact sq_nonneg _

omit [Fintype Vertex] in
theorem regionHeat_le_scaled_energy {duration cap : ℝ} (time : 0 ≤ duration)
    (capBound : ∀ e, weight e ≤ cap) (x : Edge → ℝ) :
    G.regionHeat weight duration x ≤ duration * cap * G.energy x := by
  rw [regionHeat, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ time
  rw [regionCross, energy, energyPair, energyPair, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold weightedCurrent
  calc
    _ = weight e * (G.resistance e * x e ^ 2) := by ring
    _ ≤ cap * (G.resistance e * x e ^ 2) :=
      mul_le_mul_of_nonneg_right (capBound e) (mul_nonneg (G.resistance_pos e).le (sq_nonneg _))
    _ = _ := by ring

omit [Fintype Vertex] in
theorem region_heat_interval_of_error_heat {reference target : Edge → ℝ} {duration W : ℝ}
    (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (error : G.regionHeat weight duration (target - reference) ≤ W) :
    let q := G.regionHeat weight duration reference
    G.regionHeat weight duration target ∈ Set.Icc (max 0 (Real.sqrt q - Real.sqrt W) ^ 2)
      ((Real.sqrt q + Real.sqrt W) ^ 2) := by
  let m := G.toRegionHeatSpace weight duration
  have heatEq (x : Edge → ℝ) : G.regionHeat weight duration x = ‖m x‖ ^ 2 :=
    G.regionHeat_eq_norm_sq weight time nonneg x
  have dist : ‖m target - m reference‖ ≤ Real.sqrt W := by
    simpa only [heatEq, map_sub, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt error
  have forward := (norm_sub_norm_le (m target) (m reference)).trans dist
  have backward : ‖m reference‖ - ‖m target‖ ≤ Real.sqrt W :=
    (norm_sub_norm_le _ _).trans (by simpa only [norm_sub_rev] using dist)
  have lo : max 0 (‖m reference‖ - Real.sqrt W) ≤ ‖m target‖ :=
    max_le (norm_nonneg _) (by linarith only [backward])
  have hi : ‖m target‖ ≤ ‖m reference‖ + Real.sqrt W := by linarith only [forward]
  dsimp only
  simp only [heatEq, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨(sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr lo,
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hi)).mpr hi⟩

omit [Fintype Vertex] in
theorem regional_heat_interval_of_cross {i₀ η : Edge → ℝ} {duration lo hi W : ℝ}
    (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (cross : G.regionCross weight i₀ η ∈ Set.Icc lo hi)
    (remainder : G.regionHeat weight duration η ≤ W) :
    G.regionHeat weight duration (i₀ - η) ∈
      Set.Icc (max 0 (G.regionHeat weight duration i₀ - 2 * duration * hi))
        (G.regionHeat weight duration i₀ - 2 * duration * lo + W) := by
  have factor : 0 ≤ 2 * duration := mul_nonneg zero_le_two time
  have lower := mul_le_mul_of_nonneg_left cross.1 factor
  have upper := mul_le_mul_of_nonneg_left cross.2 factor
  have expansion := G.regionHeat_sub weight duration i₀ η
  refine ⟨max_le (G.regionHeat_nonneg weight time nonneg _) ?_, ?_⟩
  · linarith only [expansion, upper, G.regionHeat_nonneg weight time nonneg η]
  · linarith only [expansion, lower, remainder]

end Graph

/-- The midpoint current is the center of a heat enclosure. -/
theorem Witness.midpoint_heat_interval (w : Witness G b) (c : Correction G b) (weight j : Edge → ℝ)
    {duration cap : ℝ} (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (capBound : ∀ e, weight e ≤ cap) :
    let q := G.regionHeat weight duration (j - w.midpoint)
    let W := duration * cap * w.gapSq / 4
    G.regionHeat weight duration (j - c.current) ∈
      Set.Icc (max 0 (Real.sqrt q - Real.sqrt W) ^ 2) ((Real.sqrt q + Real.sqrt W) ^ 2) := by
  dsimp only
  apply G.region_heat_interval_of_error_heat weight time nonneg
  have split : j - c.current - (j - w.midpoint) = w.midpoint - c.current := by abel
  have energyRev : G.energy (w.midpoint - c.current) = G.energy (c.current - w.midpoint) := by
    simp only [G.energy_eq_norm_sq, map_sub, norm_sub_rev]
  rw [split]
  refine (G.regionHeat_le_scaled_energy weight time capBound _).trans ?_
  rw [energyRev, w.midpoint_radius_sq c, mul_div_assoc]

theorem Correction.aggregate_cross_identity (η : Correction G d) (weight i₀ : Edge → ℝ)
    (adjoint : Correction G (G.aggregateLoad weight i₀)) :
    G.regionCross weight i₀ η.current = G.energyPair η.current adjoint.current := by
  rw [G.energyPair_comm η.current adjoint.current]
  change G.regionCross weight i₀ (G.gradient η.potential) =
    G.energyPair adjoint.current (G.gradient η.potential)
  rw [G.aggregate_gradient_pairing, G.pair_gradient, adjoint.current_feasible]

theorem Witness.regional_remainder_le (w : Witness G b) (c : Correction G b) (weight : Edge → ℝ)
    {duration cap : ℝ} (time : 0 ≤ duration) (capNonneg : 0 ≤ cap)
    (capBound : ∀ e, weight e ≤ cap) :
    G.regionHeat weight duration (c.current - w.gradient) ≤ duration * cap * w.gapSq := by
  refine (G.regionHeat_le_scaled_energy weight time capBound _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg time capNonneg)
  rw [w.gap_identity c]
  exact le_add_of_nonneg_left (G.energy_nonneg _)

/-- The adjoint witness serves one aggregate of the reference current `j - g`. -/
theorem Witness.regional_heat_interval (w : Witness G b) (c : Correction G b) (weight j : Edge → ℝ)
    (z : Witness G (G.aggregateLoad weight (j - w.gradient)))
    (y : Correction G (G.aggregateLoad weight (j - w.gradient)))
    {duration W : ℝ} (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e)
    (remainder : G.regionHeat weight duration (c.current - w.gradient) ≤ W) :
    let i₀ := j - w.gradient
    let center := w.residual.signedCenter z
    let radius := Real.sqrt (w.gapSq * z.gapSq) / 2
    G.regionHeat weight duration (j - c.current) ∈
      Set.Icc (max 0 (G.regionHeat weight duration i₀ - 2 * duration * (center + radius)))
        (G.regionHeat weight duration i₀ - 2 * duration * (center - radius) + W) := by
  dsimp only
  have split : j - c.current = (j - w.gradient) - (c.current - w.gradient) := by abel
  rw [split]
  refine G.regional_heat_interval_of_cross weight time nonneg ?_ remainder
  let η : Correction G (b - G.divergence w.gradient) := c.residual w.potential
  have current : η.current = c.current - w.gradient := c.residual_current w.potential
  rw [← current, η.aggregate_cross_identity weight (j - w.gradient) y]
  simpa only [Witness.residual_gapSq] using w.residual.half_product_interval z η y

section Sharpness

private def coordinates (x y : ℝ) (i : Fin 2) : ℝ := if i = 0 then x else y

private def parallel : Graph (Fin 2) (Fin 2) where
  tail := fun _ ↦ 0
  head := fun _ ↦ 1
  resistance := fun _ ↦ 1
  resistance_pos := fun _ ↦ zero_lt_one

private theorem parallel_divergence (x y : ℝ) :
    parallel.divergence (coordinates x y) = coordinates (-(x + y)) (x + y) := by
  funext v
  fin_cases v <;> norm_num [Graph.divergence, Graph.incidence, mulVec, dotProduct,
    coordinates, parallel, Fin.sum_univ_two]
  ring

private theorem parallel_gradient (p : ℝ) :
    parallel.gradient (coordinates 0 p) = coordinates p p := by
  funext e
  fin_cases e <;> norm_num [Graph.gradient, Graph.incidence, transpose_apply, mulVec, dotProduct,
    coordinates, parallel, Fin.sum_univ_two]

private theorem parallel_pair (x₁ x₂ y₁ y₂ : ℝ) :
    parallel.energyPair (coordinates x₁ x₂) (coordinates y₁ y₂) = x₁ * y₁ + x₂ * y₂ := by
  norm_num [Graph.energyPair, parallel, coordinates, Fin.sum_univ_two]

private theorem coordinates_sub (x₁ x₂ y₁ y₂ : ℝ) :
    coordinates x₁ x₂ - coordinates y₁ y₂ = coordinates (x₁ - y₁) (x₂ - y₂) := by
  funext e
  by_cases h : e = 0 <;> simp [coordinates, h, Pi.sub_apply]

private def sampleDemand : Fin 2 → ℝ := coordinates (-2) 2

private def sampleCorrection : Correction parallel sampleDemand where
  potential := coordinates 0 1
  feasible := by
    rw [parallel_gradient, parallel_divergence]
    norm_num [sampleDemand]

private def sampleWitness (x y p : ℝ) (sum : x + y = 2) : Witness parallel sampleDemand where
  flow := coordinates x y
  potential := coordinates 0 p
  feasible := by rw [parallel_divergence, sum, sampleDemand]

/-- Two parallel edges attain both endpoints with nonzero demand and positive gaps. -/
theorem half_product_bound_sharp :
    ∃ (G : Graph (Fin 2) (Fin 2)) (b : Fin 2 → ℝ) (c : Correction G b)
      (w plus minus : Witness G b),
      b 0 ≠ 0 ∧ w.gapSq = 4 ∧ plus.gapSq = 4 ∧ minus.gapSq = 4 ∧
        G.energyPair c.current c.current - w.signedCenter plus =
          Real.sqrt (w.gapSq * plus.gapSq) / 2 ∧
        G.energyPair c.current c.current - w.signedCenter minus =
          -(Real.sqrt (w.gapSq * minus.gapSq) / 2) := by
  refine ⟨parallel, sampleDemand, sampleCorrection, sampleWitness 2 0 0 (by norm_num),
    sampleWitness 0 2 0 (by norm_num), sampleWitness 2 0 2 (by norm_num), ?_⟩
  have sqrtSixteen : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [sampleDemand, sampleCorrection, sampleWitness, Correction.current, Witness.gapSq,
    Witness.gradient, Witness.signedCenter, Graph.energy, parallel_gradient, coordinates_sub,
    parallel_pair, coordinates, sqrtSixteen]

end Sharpness

/-- info: 'Mhd.LocalHeatAdjoint.Graph.pair_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.pair_gradient

/-- info: 'Mhd.LocalHeatAdjoint.Graph.ofFaces_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.ofFaces_divergence

/-- info: 'Mhd.LocalHeatAdjoint.Graph.ofFaces_regionHeat_eq_ownerHeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.ofFaces_regionHeat_eq_ownerHeat

/-- info: 'Mhd.LocalHeatAdjoint.Correction.eq_of_minimal_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Correction.eq_of_minimal_energy

/-- info: 'Mhd.LocalHeatAdjoint.Witness.gap_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.gap_identity

/-- info: 'Mhd.LocalHeatAdjoint.Witness.midpoint_radius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.midpoint_radius_sq

/-- info: 'Mhd.LocalHeatAdjoint.Witness.midpoint_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.midpoint_heat_interval

/-- info: 'Mhd.LocalHeatAdjoint.Witness.gap_eq_energy_interval_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.gap_eq_energy_interval_width

/-- info: 'Mhd.LocalHeatAdjoint.Correction.half_product_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Correction.half_product_residue

/-- info: 'Mhd.LocalHeatAdjoint.Witness.half_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.half_product_bound

/-- info: 'Mhd.LocalHeatAdjoint.half_product_bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_product_bound_sharp

/-- info: 'Mhd.LocalHeatAdjoint.Graph.aggregate_gradient_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.aggregate_gradient_pairing

/-- info: 'Mhd.LocalHeatAdjoint.Graph.regional_heat_interval_of_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.regional_heat_interval_of_cross

/-- info: 'Mhd.LocalHeatAdjoint.Witness.regional_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.regional_heat_interval

end

end Mhd.LocalHeatAdjoint
