import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Joint adjoint certificates for signed probes

The trials and feasible flows for all probes live on one finite resistance graph.
The source can be a residual after subtracting a common load potential. Its sign
and the corresponding trial response are retained in every probe coordinate.
-/

namespace Mhd.LocalAdjointJoint

open Mhd.LocalHeatAdjoint Matrix
open scoped InnerProductSpace MatrixOrder

noncomputable section

variable {Vertex Edge Probe : Type*} [Fintype Edge] {G : Graph Vertex Edge}

/-- Resistance-weighted Gram matrix of a family of signed flow columns. -/
def energyGram (G : Graph Vertex Edge) (f : Probe → Edge → ℝ) : Matrix Probe Probe ℝ :=
  Matrix.of fun i j ↦ G.energyPair (f i) (f j)

private theorem energyGram_eq_gram (G : Graph Vertex Edge) (f : Probe → Edge → ℝ) :
    energyGram G f = gram ℝ (fun i ↦ G.toEnergySpace (f i)) := by
  ext i j
  exact G.energyPair_eq_inner _ _

theorem energyGram_nonneg [Finite Probe] (G : Graph Vertex Edge) (f : Probe → Edge → ℝ) :
    0 ≤ energyGram G f := by
  rw [energyGram_eq_gram]
  exact (posSemidef_gram ..).nonneg

private theorem energyGram_quadratic [Fintype Probe] (G : Graph Vertex Edge)
    (f : Probe → Edge → ℝ) (a : Probe → ℝ) :
    a ⬝ᵥ (energyGram G f *ᵥ a) = ‖∑ i, a i • G.toEnergySpace (f i)‖ ^ 2 := by
  rw [energyGram_eq_gram, ← real_inner_self_eq_norm_sq]
  simpa only [star_trivial] using
    (star_dotProduct_gram_mulVec (fun i ↦ G.toEnergySpace (f i)) a a)

variable [Fintype Vertex] {load : Probe → Vertex → ℝ}

/-- Each submitted column is the feasible flow minus its trial gradient. -/
def checkedGram (w : ∀ i, Witness G (load i)) : Matrix Probe Probe ℝ :=
  energyGram G (fun i ↦ (w i).flow - (w i).gradient)

/-- Exact Gram of the gradient errors in all trial columns. -/
def errorGram (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) :
    Matrix Probe Probe ℝ :=
  energyGram G (fun i ↦ (c i).current - (w i).gradient)

private theorem cycle_pair_error {d e : Vertex → ℝ} (c : Correction G d) (w : Witness G d)
    (z : Correction G e) (t : Witness G e) :
    G.energyPair (w.flow - c.current) (z.current - t.gradient) = 0 := by
  change G.energyPair _ (G.gradient z.potential - G.gradient t.potential) = 0
  rw [← G.gradient_sub]
  apply G.cycle_orthogonal_gradient
  rw [G.divergence_sub, w.feasible, c.current_feasible, sub_self]

/-- The excess in the checked Gram is exactly the Gram of the circulations. -/
theorem checkedGram_decomposition (c : ∀ i, Correction G (load i))
    (w : ∀ i, Witness G (load i)) :
    checkedGram w = errorGram c w + energyGram G (fun i ↦ (w i).flow - (c i).current) := by
  have split (i : Probe) : (w i).flow - (w i).gradient =
      ((c i).current - (w i).gradient) + ((w i).flow - (c i).current) := by abel
  ext i j
  change G.energyPair ((w i).flow - (w i).gradient) ((w j).flow - (w j).gradient) =
    G.energyPair _ _ + G.energyPair _ _
  rw [split i, split j]
  simp only [G.energyPair_eq_inner, map_add, inner_add_left, inner_add_right]
  simp only [← G.energyPair_eq_inner, cycle_pair_error]
  rw [G.energyPair_comm ((c i).current - (w i).gradient) ((w j).flow - (c j).current),
    cycle_pair_error]
  ring

/-- Loewner order includes singular checked Grams and every signed combination of probes. -/
theorem errorGram_le_checkedGram [Finite Probe] (c : ∀ i, Correction G (load i))
    (w : ∀ i, Witness G (load i)) : errorGram c w ≤ checkedGram w := by
  rw [checkedGram_decomposition c w]
  exact le_add_of_nonneg_right (energyGram_nonneg ..)

/-- Voltage errors evaluate all trial errors on the same signed demand. -/
def responseError (b : Vertex → ℝ) (c : ∀ i, Correction G (load i))
    (w : ∀ i, Witness G (load i)) (i : Probe) : ℝ :=
  b ⬝ᵥ ((c i).potential - (w i).potential)

theorem responseError_eq_pair {b : Vertex → ℝ} {x : Edge → ℝ} (feasible : G.divergence x = b)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) (i : Probe) :
    responseError b c w i = G.energyPair ((c i).current - (w i).gradient) x := by
  rw [G.energyPair_comm]
  change b ⬝ᵥ _ = G.energyPair x (G.gradient _ - G.gradient _)
  rw [← G.gradient_sub, G.pair_gradient, feasible]

/-- After subtracting a common load potential, each center is the work of its
signed demand on that potential plus its trial voltage on the residual. -/
theorem common_potential_center (b q : Vertex → ℝ) (c : ∀ i, Correction G (load i))
    (w : ∀ i, Witness G (load i)) (i : Probe) :
    let residual := b - G.divergence (G.gradient q)
    b ⬝ᵥ (c i).potential = (load i ⬝ᵥ q + residual ⬝ᵥ (w i).potential) +
      responseError residual c w i := by
  have work : G.divergence (G.gradient q) ⬝ᵥ (c i).potential = load i ⬝ᵥ q := by
    calc
      _ = G.energyPair (G.gradient q) (c i).current := (G.pair_gradient ..).symm
      _ = G.energyPair (c i).current (G.gradient q) := G.energyPair_comm ..
      _ = _ := by rw [G.pair_gradient, (c i).current_feasible]
  simp only [responseError, dotProduct_sub, sub_dotProduct, work]
  ring

variable [Fintype Probe]

/-- The squared signed contraction is bounded by the true error Gram. Any one
feasible flow certifies the source energy, including the exact source correction. -/
theorem response_contraction_true {b : Vertex → ℝ} {x : Edge → ℝ} {Δ : ℝ}
    (feasible : G.divergence x = b) (budget : G.energy x ≤ Δ)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) (a : Probe → ℝ) :
    (a ⬝ᵥ responseError b c w) ^ 2 ≤ Δ * (a ⬝ᵥ (errorGram c w *ᵥ a)) := by
  let u := ∑ i, a i • G.toEnergySpace ((c i).current - (w i).gradient)
  have linear : a ⬝ᵥ responseError b c w = ⟪u, G.toEnergySpace x⟫_ℝ := by
    simp only [u, sum_inner, real_inner_smul_left, ← G.energyPair_eq_inner, dotProduct,
      responseError_eq_pair feasible c w]
  have cs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    (abs_real_inner_le_norm u (G.toEnergySpace x))
  rw [sq_abs, mul_pow, ← G.energy_eq_norm_sq] at cs
  rw [linear, errorGram, energyGram_quadratic]
  exact cs.trans (by simpa only [mul_comm (‖u‖ ^ 2)] using
    (mul_le_mul_of_nonneg_left budget (sq_nonneg ‖u‖)))

/-- The computable flow–gradient Gram controls every coefficient vector. -/
theorem response_contraction {b : Vertex → ℝ} {x : Edge → ℝ} {Δ : ℝ}
    (feasible : G.divergence x = b) (budget : G.energy x ≤ Δ)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) (a : Probe → ℝ) :
    (a ⬝ᵥ responseError b c w) ^ 2 ≤ Δ * (a ⬝ᵥ (checkedGram w *ᵥ a)) := by
  apply (response_contraction_true feasible budget c w a).trans
  apply mul_le_mul_of_nonneg_left _ ((G.energy_nonneg x).trans budget)
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp (errorGram_le_checkedGram c w)).dotProduct_mulVec_nonneg a

/-- The matrix form `y yᵀ ≤ Δ G ≤ Δ M` uses Loewner order throughout. -/
theorem response_outer_bounds {b : Vertex → ℝ} {x : Edge → ℝ} {Δ : ℝ}
    (feasible : G.divergence x = b) (budget : G.energy x ≤ Δ)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) :
    let y := responseError b c w
    vecMulVec y y ≤ Δ • errorGram c w ∧ Δ • errorGram c w ≤ Δ • checkedGram w := by
  intro y
  have hΔ := (G.energy_nonneg x).trans budget
  have he : (errorGram c w).PosSemidef := (energyGram_nonneg ..).posSemidef
  have hy : (vecMulVec y y).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star y
  constructor
  · rw [Matrix.le_iff]
    apply PosSemidef.of_dotProduct_mulVec_nonneg ((he.smul hΔ).isHermitian.sub hy.isHermitian)
    intro a
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm y a, ← sq]
    exact response_contraction_true feasible budget c w a
  · rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (errorGram_le_checkedGram c w)).smul hΔ

/-- A null combination of submitted columns has identically zero signed response error. -/
theorem response_null {b : Vertex → ℝ} {x : Edge → ℝ} (feasible : G.divergence x = b)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) (a : Probe → ℝ)
    (null : checkedGram w *ᵥ a = 0) : a ⬝ᵥ responseError b c w = 0 := by
  have h := response_contraction feasible (le_refl _) c w a
  rw [null, dotProduct_zero, mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

/-- The response lies in the range of the checked Gram. A preimage of the
response has Gram energy at most the common budget, even for a singular Gram. -/
theorem response_range_certificate {b : Vertex → ℝ} {x : Edge → ℝ} {Δ : ℝ}
    (feasible : G.divergence x = b) (budget : G.energy x ≤ Δ)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) :
    ∃ z, checkedGram w *ᵥ z = responseError b c w ∧ z ⬝ᵥ responseError b c w ≤ Δ := by
  classical
  let M := checkedGram w
  let T := M.toEuclideanLin
  have herm : M.IsHermitian := (energyGram_nonneg ..).posSemidef.isHermitian
  have selfAdj : T.adjoint = T := by
    change M.toEuclideanLin.adjoint = M.toEuclideanLin
    rw [← M.toEuclideanLin_conjTranspose_eq_adjoint, herm.eq]
  have ortho : WithLp.toLp 2 (responseError b c w) ∈ T.kerᗮ := by
    apply (Submodule.mem_orthogonal' ..).mpr
    intro u hu
    have null : checkedGram w *ᵥ WithLp.ofLp u = 0 :=
      congrArg WithLp.ofLp (LinearMap.mem_ker.mp hu)
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial] using
      (response_null feasible c w (WithLp.ofLp u) null)
  rw [LinearMap.orthogonal_ker, selfAdj] at ortho
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ortho
  let z := WithLp.ofLp u
  have hz : checkedGram w *ᵥ z = responseError b c w := congrArg WithLp.ofLp hu
  refine ⟨z, hz, ?_⟩
  have h := response_contraction feasible budget c w z
  rw [hz] at h
  by_contra! gt
  have pos := ((G.energy_nonneg x).trans budget).trans_lt gt
  nlinarith only [h, mul_pos pos (sub_pos.mpr gt)]

/-- An inconsistent center shift in a null direction violates the joint bound
for every scalar energy allowance. -/
theorem shifted_center_violates_null {b : Vertex → ℝ} {x : Edge → ℝ} (feasible : G.divergence x = b)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i)) (a shift : Probe → ℝ)
    (null : checkedGram w *ᵥ a = 0) (moved : a ⬝ᵥ shift ≠ 0) (Δ : ℝ) :
    ¬ (a ⬝ᵥ (responseError b c w + shift)) ^ 2 ≤ Δ * (a ⬝ᵥ (checkedGram w *ᵥ a)) := by
  rw [null, dotProduct_zero, mul_zero, dotProduct_add, response_null feasible c w a null, zero_add]
  exact not_le_of_gt (sq_pos_of_ne_zero moved)

/-- Work in signed probe orientations; the heat weights can include duration,
allocation weights and resistances. -/
def weightedHeat (weight current : Probe → ℝ) : ℝ := ∑ i, weight i * current i ^ 2

/-- Signed current centers obtained from one load and the named trial potentials.
For an oriented edge probe, `scale` is the edge conductance. -/
def centeredCurrent (j scale : Probe → ℝ) (b : Vertex → ℝ) (p : Probe → Vertex → ℝ)
    (i : Probe) : ℝ := j i - scale i * (b ⬝ᵥ p i)

/-- Reciprocity identifies a signed incidence probe with the physical edge correction. -/
theorem edge_response {b : Vertex → ℝ} (source : Correction G b) (e : Edge) (s : ℝ)
    (c : Correction G (s • G.incidence.col e)) :
    (G.resistance e)⁻¹ * (b ⬝ᵥ c.potential) = s * source.current e := by
  have reciprocity : b ⬝ᵥ c.potential = (s • G.incidence.col e) ⬝ᵥ source.potential := by
    calc
      _ = G.energyPair source.current c.current := by
        change _ = G.energyPair source.current (G.gradient c.potential)
        rw [G.pair_gradient, source.current_feasible]
      _ = G.energyPair c.current source.current := G.energyPair_comm ..
      _ = _ := by
        change G.energyPair c.current (G.gradient source.potential) = _
        rw [G.pair_gradient, c.current_feasible]
  rw [reciprocity, smul_dotProduct, smul_eq_mul]
  change (G.resistance e)⁻¹ * (s * (G.incidence.col e ⬝ᵥ source.potential)) =
    s * ((G.incidence.col e ⬝ᵥ source.potential) / G.resistance e)
  ring

/-- With signed unit incidence probes, the exact heat in the joint enclosure is
the weighted heat of the physical corrected currents on the named edges. -/
theorem oriented_edge_heat_eq {b : Vertex → ℝ} (source : Correction G b)
    (edge : Probe → Edge) (sign : Probe → ℝ) (unit : ∀ i, sign i ^ 2 = 1)
    (c : ∀ i, Correction G (sign i • G.incidence.col (edge i)))
    (j : Edge → ℝ) (weight : Probe → ℝ) :
    weightedHeat weight (centeredCurrent (fun i ↦ sign i * j (edge i))
      (fun i ↦ (G.resistance (edge i))⁻¹) b (fun i ↦ (c i).potential)) =
      weightedHeat weight (fun i ↦ (j - source.current) (edge i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [centeredCurrent, edge_response source (edge i) (sign i) (c i), ← mul_sub, mul_pow, unit i,
    one_mul]
  rfl

private theorem heat_expansion (weight h scale y : Probe → ℝ) :
    weightedHeat weight (fun i ↦ h i - scale i * y i) =
      weightedHeat weight h - 2 * ((fun i ↦ weight i * scale i * h i) ⬝ᵥ y) +
        ∑ i, weight i * scale i ^ 2 * y i ^ 2 := by
  unfold weightedHeat dotProduct
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Heat for the named demand `b` and baseline probe currents `j`. If `b` is
a residual, these are the residual problem's currents and heat. The full
physical heat from an original current is enclosed in
`full_physical_heat_interval_of_common_potential` below. -/
theorem corrected_heat_interval {b : Vertex → ℝ} {x : Edge → ℝ} {Δ : ℝ}
    (feasible : G.divergence x = b) (budget : G.energy x ≤ Δ)
    (c : ∀ i, Correction G (load i)) (w : ∀ i, Witness G (load i))
    (j scale weight : Probe → ℝ) (weight_nonneg : ∀ i, 0 ≤ weight i) :
    let h := centeredCurrent j scale b (fun i ↦ (w i).potential)
    let v := fun i ↦ weight i * scale i * h i
    let radius := Real.sqrt (Δ * (v ⬝ᵥ (checkedGram w *ᵥ v)))
    let trace := ∑ i, weight i * scale i ^ 2 * checkedGram w i i
    weightedHeat weight (centeredCurrent j scale b (fun i ↦ (c i).potential)) ∈
      Set.Icc (max 0 (weightedHeat weight h - 2 * radius))
        (weightedHeat weight h + 2 * radius + Δ * trace) := by
  classical
  intro h v radius trace
  let y := responseError b c w
  have centers : centeredCurrent j scale b (fun i ↦ (c i).potential) =
      fun i ↦ h i - scale i * y i := by
    funext i
    simp only [h, y, centeredCurrent, responseError, dotProduct_sub]
    ring
  have linear := abs_le.mp (Real.abs_le_sqrt (response_contraction feasible budget c w v))
  change -radius ≤ v ⬝ᵥ y ∧ v ⬝ᵥ y ≤ radius at linear
  have diagonal (i : Probe) : y i ^ 2 ≤ Δ * checkedGram w i i := by
    simpa only [single_one_dotProduct, mulVec_single_one, col_apply] using
      response_contraction feasible budget c w (Pi.single i 1)
  have qnonneg : 0 ≤ ∑ i, weight i * scale i ^ 2 * y i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (weight_nonneg i) (sq_nonneg _)) (sq_nonneg _)
  have qbound : ∑ i, weight i * scale i ^ 2 * y i ^ 2 ≤ Δ * trace := by
    rw [show Δ * trace = ∑ i, Δ * (weight i * scale i ^ 2 * checkedGram w i i) from
      Finset.mul_sum ..]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (weight i * scale i ^ 2) * (Δ * checkedGram w i i) :=
        mul_le_mul_of_nonneg_left (diagonal i) (mul_nonneg (weight_nonneg i) (sq_nonneg _))
      _ = _ := by ring
  rw [centers]
  constructor
  · apply max_le
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (weight_nonneg i) (sq_nonneg _)
    · rw [heat_expansion]
      change _ ≤ weightedHeat weight h - 2 * (v ⬝ᵥ y) + _
      linarith only [linear.2, qnonneg]
  · rw [heat_expansion]
    change weightedHeat weight h - 2 * (v ⬝ᵥ y) + _ ≤ _
    linarith only [linear.1, qbound]

/-- Full corrected heat on the named edges of the original current `j`. One
residual flow supplies the budget after removing the common potential `q`.
Each signed probe center restores its load's work on `q`. -/
theorem full_physical_heat_interval_of_common_potential (j : Edge → ℝ)
    (source : Correction G (G.divergence j)) (q : Vertex → ℝ)
    (edge : Probe → Edge) (sign : Probe → ℝ) (unit : ∀ i, sign i ^ 2 = 1)
    (w : ∀ i, Witness G (sign i • G.incidence.col (edge i)))
    {x : Edge → ℝ} {Δ : ℝ} (feasible : G.divergence x = G.divergence (j - G.gradient q))
    (budget : G.energy x ≤ Δ) (weight : Probe → ℝ) (nonneg : ∀ i, 0 ≤ weight i) :
    let r := G.divergence (j - G.gradient q)
    let scale := fun i ↦ (G.resistance (edge i))⁻¹
    let h := fun i ↦ sign i * j (edge i) - scale i *
      ((sign i • G.incidence.col (edge i)) ⬝ᵥ q + r ⬝ᵥ (w i).potential)
    let v := fun i ↦ weight i * scale i * h i
    let radius := Real.sqrt (Δ * (v ⬝ᵥ (checkedGram w *ᵥ v)))
    let trace := ∑ i, weight i * scale i ^ 2 * checkedGram w i i
    weightedHeat weight (fun i ↦ (j - source.current) (edge i)) ∈
      Set.Icc (max 0 (weightedHeat weight h - 2 * radius))
        (weightedHeat weight h + 2 * radius + Δ * trace) := by
  intro r scale h v radius trace
  let c (i : Probe) := (w i).exactCorrection
  let shifted (i : Probe) :=
    sign i * j (edge i) - scale i * ((sign i • G.incidence.col (edge i)) ⬝ᵥ q)
  have trialCenter : centeredCurrent shifted scale r (fun i ↦ (w i).potential) = h := by
    funext i
    simp only [centeredCurrent, shifted, h]
    ring
  have exactCenter : centeredCurrent (fun i ↦ sign i * j (edge i)) scale (G.divergence j)
      (fun i ↦ (c i).potential) = centeredCurrent shifted scale r (fun i ↦ (c i).potential) := by
    funext i
    have work : G.divergence j ⬝ᵥ (c i).potential =
        (sign i • G.incidence.col (edge i)) ⬝ᵥ q + r ⬝ᵥ (c i).potential := by
      rw [common_potential_center (G.divergence j) q c w i]
      simp only [responseError, r, G.divergence_sub, dotProduct_sub]
      ring
    simp only [centeredCurrent, shifted, work]
    ring
  rw [← oriented_edge_heat_eq source edge sign unit c j weight, exactCenter]
  simpa only [trialCenter] using
    corrected_heat_interval (b := r) feasible budget c w shifted scale weight nonneg

namespace ParallelCircuit

private theorem triple_last {α : Type*} (a b d : α) : ![a, b, d] (2 : Fin 3) = d := rfl

/-- The named probes are edges 0 and 1 of a two-vertex circuit. Edge 2 closes
the circuit with resistance two. The trial witnesses use only edges 0 and 1. -/
def circuit : Graph (Fin 2) (Fin 3) where
  tail := ![0, 1, 0]
  head := ![1, 0, 1]
  resistance := ![1, 1, 2]
  resistance_pos e := by fin_cases e <;> norm_num

private theorem divergence (a b d : ℝ) :
    circuit.divergence ![a, b, d] = ![-a + b - d, a - b + d] := by
  funext v
  fin_cases v <;>
    norm_num [Graph.divergence, Graph.incidence, mulVec, dotProduct, circuit, Fin.sum_univ_three,
      triple_last] <;>
    ring

private theorem gradient (a : ℝ) : circuit.gradient ![0, a] = ![a, -a, a / 2] := by
  funext e
  fin_cases e <;>
    norm_num [Graph.gradient, Graph.incidence, transpose_apply, mulVec, dotProduct, circuit,
      Fin.sum_univ_two]

def orientation : Fin 2 → ℝ := ![1, -1]

def demand (i : Fin 2) : Fin 2 → ℝ := ![-orientation i, orientation i]

theorem demand_is_edge (i : Fin 2) : demand i = circuit.incidence.col i.castSucc := by
  funext v
  fin_cases i <;> fin_cases v <;> norm_num [demand, orientation, circuit, Graph.incidence, col]

def trial (i : Fin 2) : Witness circuit (demand i) where
  flow := ![orientation i / 2, -orientation i / 2, 0]
  potential := 0
  feasible := by
    rw [divergence]
    funext v
    fin_cases v <;> simp [demand] <;> ring

def adjoint (i : Fin 2) : Correction circuit (demand i) where
  potential := ![0, 2 * orientation i / 5]
  feasible := by
    rw [gradient, divergence]
    funext v
    fin_cases v <;> simp [demand] <;> ring

theorem checked_entries (i j : Fin 2) :
    checkedGram trial i j = orientation i * orientation j / 2 := by
  change circuit.energyPair _ _ = _
  simp only [trial, Witness.gradient, Graph.gradient_zero, sub_zero]
  simp [Graph.energyPair, circuit, Fin.sum_univ_three, triple_last]
  ring

theorem true_entries (i j : Fin 2) :
    errorGram adjoint trial i j = 2 * orientation i * orientation j / 5 := by
  change circuit.energyPair _ _ = _
  simp only [adjoint, trial, Correction.current, Witness.gradient, Graph.gradient_zero, sub_zero,
    gradient]
  simp [Graph.energyPair, circuit, Fin.sum_univ_three, triple_last]
  ring

theorem checked_null : checkedGram trial *ᵥ (fun _ ↦ 1) = 0 := by
  funext i
  simp [mulVec, dotProduct, Fin.sum_univ_two, checked_entries, orientation]
  ring

/-- Unit-duration heat on both probed edges, each with unit weight, resistance
and center. Edge 2 has zero heat weight. -/
def heat (y : Fin 2 → ℝ) : ℝ := (1 - y 0) ^ 2 + (1 - y 1) ^ 2

/-- The nonzero diagonals contribute only to the quadratic remainder. -/
theorem joint_heat_enclosure {b : Fin 2 → ℝ} {x : Fin 3 → ℝ}
    (feasible : circuit.divergence x = b) (budget : circuit.energy x ≤ 1 / 2) :
    heat (responseError b adjoint trial) ∈ Set.Icc 2 (5 / 2) := by
  have h := corrected_heat_interval feasible budget adjoint trial (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  norm_num [heat, weightedHeat, centeredCurrent, responseError, trial, dotProduct, mulVec,
    Fin.sum_univ_two, checked_entries, orientation] at h ⊢
  exact h

def supplied : Fin 3 → ℝ := ![1, 1, 1 / 2]

def sourceFlow : Fin 3 → ℝ := ![0, 0, 1 / 2]

theorem source_feasible : circuit.divergence sourceFlow = circuit.divergence supplied := by
  norm_num [sourceFlow, supplied, divergence]

theorem source_energy : circuit.energy sourceFlow = 1 / 2 := by
  norm_num [Graph.energy, Graph.energyPair, circuit, sourceFlow, Fin.sum_univ_three, triple_last]

def source : Correction circuit (circuit.divergence supplied) where
  potential := ![0, 1 / 5]
  feasible := by norm_num [gradient, divergence, supplied]

private theorem region_on_probes (x : Fin 3 → ℝ) : circuit.regionHeat ![1, 1, 0] 1 x =
    weightedHeat (fun _ : Fin 2 ↦ 1) (fun i ↦ x i.castSucc) := by
  norm_num [Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent,
    weightedHeat, circuit, Fin.sum_univ_three, Fin.sum_univ_two, triple_last, sq]

/-- The third edge supplies the half-unit source. The certificate includes the
physical corrected heat in the request, and direct evaluation gives 52/25. -/
theorem physical_heat_verdict :
    let H := circuit.regionHeat ![1, 1, 0] 1 (supplied - source.current)
    H ∈ Set.Icc 2 (5 / 2) ∧ H = 52 / 25 := by
  intro H
  constructor
  · let edgeAdjoint (i : Fin 2) : Correction circuit ((1 : ℝ) • circuit.incidence.col i.castSucc) :=
      { potential := (adjoint i).potential
        feasible := by rw [(adjoint i).feasible, demand_is_edge, one_smul] }
    have bridge := oriented_edge_heat_eq source Fin.castSucc (fun _ : Fin 2 ↦ 1)
      (fun _ ↦ by norm_num) edgeAdjoint supplied (fun _ ↦ 1)
    have observed : heat (responseError (circuit.divergence supplied) adjoint trial) =
        weightedHeat (fun _ : Fin 2 ↦ 1) (fun i ↦ (supplied - source.current) i.castSucc) := by
      simpa [heat, weightedHeat, centeredCurrent, responseError, edgeAdjoint, trial, supplied,
        circuit, Fin.sum_univ_two] using bridge
    change circuit.regionHeat _ _ _ ∈ _
    rw [region_on_probes, ← observed]
    exact joint_heat_enclosure source_feasible source_energy.le
  · simp only [H, source, Correction.current, gradient]
    norm_num [Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent,
      circuit, supplied, Fin.sum_univ_three, triple_last]

/-- The exact common potential leaves a zero residual. The raw probe currents
have heat 2. Restoring the two signed offsets gives [52/25,52/25]. -/
theorem full_heat_from_zero_residual :
    source.potential ≠ 0 ∧ circuit.divergence (supplied - circuit.gradient source.potential) = 0 ∧
      circuit.regionHeat ![1, 1, 0] 1 (supplied - source.current) ∈ Set.Icc (52 / 25) (52 / 25) ∧
      circuit.regionHeat ![1, 1, 0] 1 supplied = 2 := by
  have residual : circuit.divergence (supplied - circuit.gradient source.potential) = 0 := by
    rw [circuit.divergence_sub, source.feasible, sub_self]
  refine ⟨?_, residual, ?_, ?_⟩
  · intro hz
    have h := congrFun hz (1 : Fin 2)
    norm_num [source] at h
  · let w (i : Fin 2) : Witness circuit ((1 : ℝ) • circuit.incidence.col i.castSucc) :=
      { flow := (trial i).flow
        potential := (trial i).potential
        feasible := by rw [(trial i).feasible, demand_is_edge, one_smul] }
    have feasible : circuit.divergence 0 =
        circuit.divergence (supplied - circuit.gradient source.potential) := by
      rw [residual, Graph.divergence, mulVec_zero]
    have budget : circuit.energy 0 ≤ 0 := by simp [Graph.energy_eq_norm_sq]
    have cert := full_physical_heat_interval_of_common_potential supplied source source.potential
      Fin.castSucc (fun _ : Fin 2 ↦ 1) (fun _ ↦ by norm_num) w feasible budget (fun _ ↦ 1)
      (fun _ ↦ zero_le_one)
    let h (i : Fin 2) := supplied i.castSucc - (circuit.resistance i.castSucc)⁻¹ *
      (demand i ⬝ᵥ source.potential)
    have centerHeat : weightedHeat (fun _ ↦ 1) h = 52 / 25 := by
      norm_num [weightedHeat, h, supplied, circuit, demand, orientation, source, dotProduct,
        Fin.sum_univ_two]
    simp only [residual, zero_dotProduct, add_zero, zero_mul, Real.sqrt_zero, mul_zero,
      sub_zero, one_mul, one_smul, ← demand_is_edge] at cert
    change weightedHeat _ _ ∈ Set.Icc (max 0 (weightedHeat _ h)) (weightedHeat _ h) at cert
    rw [centerHeat, max_eq_right (by norm_num)] at cert
    rw [region_on_probes]
    exact cert
  · norm_num [region_on_probes, weightedHeat, supplied, Fin.sum_univ_two]

/-- The evidence retained from the two scalar coordinate intervals. -/
def axisBounds (y : Fin 2 → ℝ) : Prop := ∀ i, y i ^ 2 ≤ (1 / 2) * checkedGram trial i i

private theorem axis_iff (y : Fin 2 → ℝ) :
    axisBounds y ↔ ∀ i, -(1 / 2 : ℝ) ≤ y i ∧ y i ≤ 1 / 2 := by
  have diag (i : Fin 2) : (1 / 2) * checkedGram trial i i = (1 / 2 : ℝ) ^ 2 := by
    fin_cases i <;> norm_num [checked_entries, orientation]
  simp only [axisBounds, diag, sq_le_sq, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), abs_le]

/-- The scalar box attains both 1/2 and 9/2. Both lie outside the joint request
[2,5/2], even though all scalar inequalities are checked. -/
theorem sharp_axis_enclosure :
    (∀ y, axisBounds y → heat y ∈ Set.Icc (1 / 2) (9 / 2)) ∧
      (∃ y, axisBounds y ∧ heat y = 1 / 2) ∧ (∃ y, axisBounds y ∧ heat y = 9 / 2) := by
  constructor
  · intro y hy
    have bounds (i : Fin 2) := (axis_iff y).mp hy i
    have current (i : Fin 2) : (1 / 2 : ℝ) ≤ 1 - y i ∧ 1 - y i ≤ 3 / 2 :=
      ⟨by linarith only [(bounds i).2], by linarith only [(bounds i).1]⟩
    have nonneg (i : Fin 2) : 0 ≤ 1 - y i := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans (current i).1
    have lo (i : Fin 2) := (sq_le_sq₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (nonneg i)).2 (current i).1
    have hi (i : Fin 2) := (sq_le_sq₀ (nonneg i) (by norm_num : 0 ≤ (3 / 2 : ℝ))).2 (current i).2
    exact ⟨by unfold heat; linarith only [lo 0, lo 1], by unfold heat; linarith only [hi 0, hi 1]⟩
  · constructor
    · exact ⟨fun _ ↦ 1 / 2, (axis_iff _).mpr (fun _ ↦ by norm_num), by norm_num [heat]⟩
    · exact ⟨fun _ ↦ -(1 / 2), (axis_iff _).mpr (fun _ ↦ by norm_num), by norm_num [heat]⟩

/-- The same two scalar intervals admit both heat verdicts for the joint request. -/
theorem scalar_box_ambiguous :
    (∃ y, axisBounds y ∧ heat y ∈ Set.Icc 2 (5 / 2)) ∧
      (∃ y, axisBounds y ∧ heat y ∉ Set.Icc 2 (5 / 2)) := by
  refine ⟨⟨fun _ ↦ 0, (axis_iff _).mpr (fun _ ↦ by norm_num), by norm_num [heat]⟩, ?_⟩
  obtain ⟨y, hy, val⟩ := sharp_axis_enclosure.2.2
  exact ⟨y, hy, by norm_num [val]⟩

/-- Each probe paired with its own source attains its exact scalar energy
bound. No single feasible source can give both of these signed responses. -/
theorem independent_sources_do_not_compose :
    (∀ i, circuit.energy (adjoint i).current = 2 / 5 ∧
      (responseError (demand i) adjoint trial i) ^ 2 = (2 / 5) * errorGram adjoint trial i i) ∧
    ¬ ∃ x : Fin 3 → ℝ, ∀ i, responseError (circuit.divergence x) adjoint trial i =
      responseError (demand i) adjoint trial i := by
  have self_response (i : Fin 2) : responseError (demand i) adjoint trial i = 2 / 5 := by
    fin_cases i <;>
      norm_num [responseError, adjoint, trial, demand, orientation, dotProduct, Fin.sum_univ_two]
  constructor
  · intro i
    rw [self_response, true_entries]
    simp only [adjoint, Correction.current, gradient]
    fin_cases i <;>
      norm_num [Graph.energy, Graph.energyPair, circuit, orientation, Fin.sum_univ_three, triple_last]
  · rintro ⟨x, hx⟩
    have h := response_null (G := circuit) (b := circuit.divergence x) rfl adjoint trial
      (fun _ ↦ 1) checked_null
    norm_num [dotProduct, Fin.sum_univ_two, hx, self_response] at h

end ParallelCircuit

/-- info: 'Mhd.LocalAdjointJoint.checkedGram_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedGram_decomposition

/-- info: 'Mhd.LocalAdjointJoint.common_potential_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_potential_center

/-- info: 'Mhd.LocalAdjointJoint.response_outer_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_outer_bounds

/-- info: 'Mhd.LocalAdjointJoint.response_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_range_certificate

/-- info: 'Mhd.LocalAdjointJoint.shifted_center_violates_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_center_violates_null

/-- info: 'Mhd.LocalAdjointJoint.oriented_edge_heat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oriented_edge_heat_eq

/-- info: 'Mhd.LocalAdjointJoint.corrected_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corrected_heat_interval

/-- info: 'Mhd.LocalAdjointJoint.full_physical_heat_interval_of_common_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_physical_heat_interval_of_common_potential

/-- info: 'Mhd.LocalAdjointJoint.ParallelCircuit.physical_heat_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelCircuit.physical_heat_verdict

/-- info: 'Mhd.LocalAdjointJoint.ParallelCircuit.full_heat_from_zero_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelCircuit.full_heat_from_zero_residual

/-- info: 'Mhd.LocalAdjointJoint.ParallelCircuit.sharp_axis_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelCircuit.sharp_axis_enclosure

/-- info: 'Mhd.LocalAdjointJoint.ParallelCircuit.independent_sources_do_not_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelCircuit.independent_sources_do_not_compose

end

end Mhd.LocalAdjointJoint
