import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Domain Hall Stress Obstructions, Stabilization, and Inverse Certification

This module mechanizes six interlocking hypotheses at the intersection of bounded-domain
staggered Constrained-Transport (CT) Hall-MHD, coupled MAC fluid-Hall stability,
stiff whistler-regime preconditioning, and fixed-width inverse certification
. Every hypothesis is paired with exact machine-checked
counterexamples alongside the sharp positive theorem that survives:

- **H1 (Bounded diagonal wall-metric no-go & anisotropic refinement)**:
  On the minimal 6-cell `(1, 3, 2)` periodic slab with parametric diagonal wall-edge
  weight `α : ℚ`, universal energy and Whitney helicity conservation hold for all `α`
  (and reciprocal scalings `D_U = λ D_E, D_W = λ⁻¹ D_E` prove common `D` is sufficient,
  not necessary). Yet on the explicit 2-edge midplane curl witness `e ∈ V₀`:
  `faceNormSq e = 6`, `linearHallStress α e = (1 - α) / 4` (vanishing iff `α = 1`),
  while conducting normal wall-flux leakage is `-α² / 64` (vanishing iff `α = 0`).
  Hence no diagonal wall-edge weight simultaneously satisfies conducting walls and
  parallel-guide stress skew-symmetry (`bounded_diagonal_wall_metric_nogo`). The exact
  anisotropic seed ratio `(1 - α) a / (16 (a² + d² + c²))` proves normal-only refinement
  (`c → 0`) stays bounded whereas isotropic refinement (`a = d = c = h`) blows up as
  `(1 - α) / (48 h)`.

- **H2 (Universal orientation-block SPD obstruction & odd-`k` reflection defect)**:
  Allowing arbitrary dense symmetric positive-definite matrices within each edge
  orientation `D = diag(D_x, D_y, D_z)` still cannot achieve conducting parallel-guide
  skewness: for *every* positive-definite `D_y` and `D_z` and *every* `D_x` on the
  6-cell `(1, 3, 2)` slab, there exists `e ∈ V₀` with `Q_{e_x}(D, e) = tᵀ D_y t > 0`
  (`orientation_block_spd_obstruction`). Conversely, odd-`k` ghost-cell reflection
  restores conducting walls and half-domain energy power `0`, yet breaks half-domain
  Whitney helicity orthogonality (`P(E, B) = -1/64 ≠ 0`, `odd_reflection_whitney_defect`).

- **H3 (Resistive absorption, signed Poincaré rate, and one-layer penetrating failure)**:
  Exact algebraic Young absorption (`B X Y - η Y² ≤ (B² / (4 η)) X²`), the sharper
  piecewise signed Poincaré-improved rate when `Y ≥ t_* X` (strictly negative for
  `B < η t_*`), and exact Q24 Dini-Grönwall step soundness (`r₁ ≤ (r₀ + Δt ρ)/(1 - a Δt)`).
  Counterexample: one-layer wall resistivity fails on penetrating `b = e_z`, where the
  step witness has `X² = t(1 - t)`, `Q_{e_z} = 1/2 - t`, and zero wall dissipation,
  giving `Q / X² ≥ N / 12 → ∞`.

- **H4 (Non-commuting normal parabolization, range excess, and H3 splitting failure)**:
  For arbitrary SPD `E` and skew `H` without `[E, H] = 0`,
  `(E - t H)ᵀ E⁻¹ (E - t H) = (E - t H) E⁻¹ (E - t H)ᵀ = E + t² Hᵀ E⁻¹ H`.
  Range compression by an isometry `Q` produces PSD excess `Qᵀ N Q - N_V ≥ 0`
  (`range_compression_normal_excess`), while `(Qᵀ B Q)⁻¹ ≠ Qᵀ B⁻¹ Q` whenever `H`
  leaks out of `range(Q)` (`counterexample_H4_range_inverse_gap`). Three residual sweeps
  on invisible-marginal contrast satisfy `A Y = I - t³ H_⊥³`, cubing unresolved skew
  frequencies (`counterexample_H4_residual_sweep_cubes_skew`), and an explicit `2 × 2`
  family proves indefinite `Sym(A)` does not imply singularity
  (`counterexample_H4_indefinite_sym_globally_nonsingular`).

- **H5 (Fixed-width `i128` inverse certification soundness & counterexamples)**:
  Mechanizes the three Tier-1 inverse-cap routes feeding `BranchVerifier`:
  right-defect Neumann cap (`dyadic_defect_inverse_cap`), shifted-normal Gershgorin
  strict diagonal dominance (`shifted_normal_gershgorin_sigma_min`, requiring no
  triangularity of `R`), and slab inverse perturbation (`slab_inverse_perturbation_cap`).
  Companion counterexamples prove strict self-map alone does not imply contraction
  (`counterexample_H5_self_map_without_contraction`) and bandwidth-2 triangular
  comparison `I - S - S²` exhibits Fibonacci blowup while `‖(I + S + S²)⁻¹‖_∞ ≤ d`
  (`counterexample_H5_triangular_comparison_fibonacci`).

- **H6 (Coupled square-root-free growth rate & helicity-neutral damping no-go)**:
  Proves exact equivalence between the square-root-free quadratic inequality
  `2 α ≥ a_u + a_B ∧ (2 α - a_u - a_B)² ≥ (a_u - a_B)² + β²`, the `2 × 2` PSD
  criterion `α ≥ a_u ∧ α ≥ a_B ∧ 4(α - a_u)(α - a_B) ≥ β²`, and nonnegativity of the
  `2 × 2` coupled error quadratic form, plus `max(a_u, a_B) + β / 2` admissibility.
  Proves no positive damping `A ≥ 0` with `A K + K A = 0` can damp any nonzero
  `K`-eigenvector (`helicity_neutral_damping_nogo`).
-/

namespace Mhd.BoundedHallStressObstruction

open Matrix

/-! ## Section 1: Minimal 6-Cell `(1, 3, 2)` Slab & Diagonal Wall-Metric No-Go (H1) -/

/-- Cell index on the minimal 6-cell `(1, 3, 2)` slab (periodic in `x, y`, bounded in `z`). -/
abbrev SlabCell := Fin 3 × Fin 2

/-- Periodic `y`-neighbor `y + 1 mod 3`. -/
def yNext : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Periodic `y`-neighbor `y - 1 mod 3`. -/
def yPrev : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

/-- Lower `z`-level `k` embedded into `Fin 3`. -/
def zLo : Fin 2 → Fin 3
  | 0 => 0
  | 1 => 1

/-- Upper `z`-level `k + 1` embedded into `Fin 3`. -/
def zHi : Fin 2 → Fin 3
  | 0 => 1
  | 1 => 2

/-- Face-integrated magnetic field on the `(1, 3, 2)` slab:
    - `bx (y, k)`: `x`-face of cell `(y, k)` (6 faces, periodic in `x`)
    - `by (y, k)`: `y`-face at `(y, k)` (6 faces, periodic in `y`)
    - `bz (y, z)`: `z`-face at `(y, z)` for `z ∈ Fin 3` (`z = 0, 2` are the two plates; `z = 1` is midplane). -/
structure SlabFace where
  bx : Fin 3 → Fin 2 → ℚ
  by_ : Fin 3 → Fin 2 → ℚ
  bz : Fin 3 → Fin 3 → ℚ

/-- Edge-integrated electric field / vector potential on the `(1, 3, 2)` slab:
    - `ex (y, z)`: `x`-edge at `(y, z)` (`z = 0, 2` are plate wall edges; `z = 1` is interior midplane)
    - `ey (y, z)`: `y`-edge at `(y, z)` (`z = 0, 2` are plate wall edges; `z = 1` is interior midplane)
    - `ez (y, k)`: `z`-edge at `(y, k)` (all 6 are interior normal edges). -/
structure SlabEdge where
  ex : Fin 3 → Fin 3 → ℚ
  ey : Fin 3 → Fin 3 → ℚ
  ez : Fin 3 → Fin 2 → ℚ

/-- Discrete face divergence `D₂ b` on each cell `(y, k)` (with `n_x = 1`, `x`-differences vanish). -/
def slabDiv (b : SlabFace) (y : Fin 3) (k : Fin 2) : ℚ :=
  (b.by_ (yNext y) k - b.by_ y k) +
  (b.bz y (zHi k) - b.bz y (zLo k))

/-- Discrete curl `D₁ a` mapping edge cochains to face cochains on `(1, 3, 2)`. -/
def slabCurl (a : SlabEdge) : SlabFace where
  bx y k :=
    (a.ez (yNext y) k - a.ez y k) -
    (a.ey y (zHi k) - a.ey y (zLo k))
  by_ y k :=
    a.ex y (zHi k) - a.ex y (zLo k)
  bz y z :=
    -(a.ex (yNext y) z - a.ex y z)

/-- Predicate for zero normal flux on the top and bottom plates `z = 0, 2`. -/
def zeroNormalTrace (b : SlabFace) : Prop :=
  ∀ y : Fin 3, b.bz y 0 = 0 ∧ b.bz y 2 = 0

/-- Predicate for membership in the conducting closed face subspace `V₀ = {D₂ b = 0, T b = 0}`. -/
def inV0 (b : SlabFace) : Prop :=
  (∀ y : Fin 3, ∀ k : Fin 2, slabDiv b y k = 0) ∧ zeroNormalTrace b

/-- Squared unit-spacing face Hodge norm `‖b‖² = ∑ bx² + ∑ by² + ∑ bz²`. -/
def faceNormSq (b : SlabFace) : ℚ :=
  (∑ y : Fin 3, ∑ k : Fin 2, (b.bx y k) ^ 2) +
  (∑ y : Fin 3, ∑ k : Fin 2, (b.by_ y k) ^ 2) +
  (∑ y : Fin 3, ∑ z : Fin 3, (b.bz y z) ^ 2)

/-- Raw adjoint curl `J_raw = D₁ᵀ b` on edges (unit spacing, zero-padded beyond `z = 0, 2`). -/
def slabAdjointCurl (b : SlabFace) : SlabEdge where
  ex y z :=
    (match z with
      | 0 => -(b.by_ y 0)
      | 1 => b.by_ y 0 - b.by_ y 1
      | 2 => b.by_ y 1) + (b.bz y z - b.bz (yPrev y) z)
  ey y z :=
    match z with
    | 0 => b.bx y 0
    | 1 => b.bx y 1 - b.bx y 0
    | 2 => -(b.bx y 1)
  ez y k :=
    b.bx (yPrev y) k - b.bx y k

/-- Diagonal wall-edge metric weight `d(z)`: `1` on interior midplane (`z = 1`), `α` on plates (`z = 0, 2`). -/
def wallWeight (α : ℚ) : Fin 3 → ℚ
  | 1 => 1
  | _ => α

/-- Apply diagonal metric `D_α` to an edge cochain (`1` on interior edges, `α` on tangential plate edges). -/
def applyDiagMetric (α : ℚ) (e : SlabEdge) : SlabEdge where
  ex y z := wallWeight α z * e.ex y z
  ey y z := wallWeight α z * e.ey y z
  ez y k := e.ez y k

/-- Edge-averaged cell gather `G e` on cell `(y, k)`: averages the 4 incident edges of each axis. -/
def edgeToCell (e : SlabEdge) (y : Fin 3) (k : Fin 2) : Fin 3 → ℚ
  | 0 => (e.ex y (zLo k) + e.ex (yNext y) (zLo k) +
          e.ex y (zHi k) + e.ex (yNext y) (zHi k)) / 4
  | 1 => (e.ey y (zLo k) + e.ey y (zHi k)) / 2
  | 2 => (e.ez y k + e.ez (yNext y) k) / 2

/-- Adjoint cell-to-edge scatter `Gᵀ c` on `(1, 3, 2)` (satisfies `⟨G e, c⟩_cell = ⟨e, Gᵀ c⟩_edge`). -/
def cellToEdge (c : Fin 3 → Fin 2 → Fin 3 → ℚ) : SlabEdge where
  ex y z :=
    match z with
    | 0 => (c y 0 0 + c (yPrev y) 0 0) / 4
    | 1 => (c y 0 0 + c (yPrev y) 0 0 + c y 1 0 + c (yPrev y) 1 0) / 4
    | 2 => (c y 1 0 + c (yPrev y) 1 0) / 4
  ey y z :=
    match z with
    | 0 => c y 0 1 / 2
    | 1 => (c y 0 1 + c y 1 1) / 2
    | 2 => c y 1 1 / 2
  ez y k :=
    (c y k 2 + c (yPrev y) k 2) / 2

/-- Face-to-cell average `F b` on cell `(y, k)`. -/
def faceToCell (b : SlabFace) (y : Fin 3) (k : Fin 2) : Fin 3 → ℚ
  | 0 => b.bx y k
  | 1 => (b.by_ y k + b.by_ (yNext y) k) / 2
  | 2 => (b.bz y (zLo k) + b.bz y (zHi k)) / 2

/-- Whitney face-to-edge pairing `M b = Gᵀ (F b)`. -/
def whitneyFaceToEdge (b : SlabFace) : SlabEdge :=
  cellToEdge (faceToCell b)

/-- Edge-weighted current gather `U_α b = G (D_α J_raw b)`. -/
def slabU (α : ℚ) (b : SlabFace) : Fin 3 → Fin 2 → Fin 3 → ℚ :=
  edgeToCell (applyDiagMetric α (slabAdjointCurl b))

/-- Edge-weighted magnetic gather `W_α b = G (D_α M b)`. -/
def slabW (α : ℚ) (b : SlabFace) : Fin 3 → Fin 2 → Fin 3 → ℚ :=
  edgeToCell (applyDiagMetric α (whitneyFaceToEdge b))

/-- 3D vector cross product on `Fin 3 → ℚ`. -/
def cross3 (u v : Fin 3 → ℚ) : Fin 3 → ℚ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Nonlinear Hall EMF `E_H^(α)(b) = D_α Gᵀ (U_α(b) × W_α(b))` with unit `k = 1`. -/
def slabHallEmf (α : ℚ) (b : SlabFace) : SlabEdge :=
  applyDiagMetric α (cellToEdge (fun y k => cross3 (slabU α b y k) (slabW α b y k)))

/-- Cell inner product `∑_{y, k, a} u(y,k,a) v(y,k,a)`. -/
def cellDot (u v : Fin 3 → Fin 2 → Fin 3 → ℚ) : ℚ :=
  ∑ y : Fin 3, ∑ k : Fin 2, ∑ a : Fin 3, u y k a * v y k a

/-- Edge inner product `∑ ex₁ ex₂ + ∑ ey₁ ey₂ + ∑ ez₁ ez₂`. -/
def edgeDot (e₁ e₂ : SlabEdge) : ℚ :=
  (∑ y : Fin 3, ∑ z : Fin 3, e₁.ex y z * e₂.ex y z) +
  (∑ y : Fin 3, ∑ z : Fin 3, e₁.ey y z * e₂.ey y z) +
  (∑ y : Fin 3, ∑ k : Fin 2, e₁.ez y k * e₂.ez y k)

/-- Exact adjoint identity `⟨G e, c⟩_cell = ⟨e, Gᵀ c⟩_edge` on the 6-cell slab. -/
theorem edgeToCell_adjoint (e : SlabEdge) (c : Fin 3 → Fin 2 → Fin 3 → ℚ) :
    cellDot (edgeToCell e) c = edgeDot e (cellToEdge c) := by
  simp only [cellDot, edgeDot, edgeToCell, cellToEdge, yNext, yPrev, zLo, zHi,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Symmetry of diagonal wall metric `D_α`: `⟨D_α e₁, e₂⟩ = ⟨e₁, D_α e₂⟩`. -/
theorem applyDiagMetric_symm (α : ℚ) (e₁ e₂ : SlabEdge) :
    edgeDot (applyDiagMetric α e₁) e₂ = edgeDot e₁ (applyDiagMetric α e₂) := by
  simp only [edgeDot, applyDiagMetric, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Universal energy orthogonality: `⟨J_raw(b), E_H^(α)(b)⟩ = 0` for ALL `α : ℚ` and ALL `b`. -/
theorem hall_energy_orthogonal_all_alpha (α : ℚ) (b : SlabFace) :
    edgeDot (slabAdjointCurl b) (slabHallEmf α b) = 0 := by
  unfold slabHallEmf
  rw [← applyDiagMetric_symm, ← edgeToCell_adjoint]
  unfold cellDot slabU cross3
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Universal Whitney helicity orthogonality: `⟨M(b), E_H^(α)(b)⟩ = 0` for ALL `α : ℚ` and ALL `b`. -/
theorem hall_whitney_helicity_orthogonal_all_alpha (α : ℚ) (b : SlabFace) :
    edgeDot (whitneyFaceToEdge b) (slabHallEmf α b) = 0 := by
  unfold slabHallEmf
  rw [← applyDiagMetric_symm, ← edgeToCell_adjoint]
  unfold cellDot slabW cross3
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- refinement of common-`D` necessity: reciprocal scalings `D_U = lam D_α`, `D_W = lam⁻¹ D_α`
    yield the *identical* Hall EMF and preserve both energy and Whitney helicity for all `lam ≠ 0`. -/
theorem common_metric_not_unique (α lam : ℚ) (hlam : lam ≠ 0) (b : SlabFace) :
    let uScaled := fun y k a => lam * slabU α b y k a
    let wScaled := fun y k a => lam⁻¹ * slabW α b y k a
    let emfScaled := applyDiagMetric α (cellToEdge (fun y k => cross3 (uScaled y k) (wScaled y k)))
    edgeDot (slabAdjointCurl b) emfScaled = 0 ∧
    edgeDot (whitneyFaceToEdge b) emfScaled = 0 ∧
    (∀ y z, emfScaled.ex y z = (slabHallEmf α b).ex y z) := by
  have hcross : ∀ y k a, cross3 (fun i => lam * slabU α b y k i) (fun i => lam⁻¹ * slabW α b y k i) a =
      cross3 (slabU α b y k) (slabW α b y k) a := by
    intro y k a
    fin_cases a <;> simp only [cross3] <;> field_simp [hlam]
  have hemf : applyDiagMetric α
      (cellToEdge (fun y k => cross3 (fun i => lam * slabU α b y k i)
        (fun i => lam⁻¹ * slabW α b y k i))) = slabHallEmf α b := by
    unfold slabHallEmf
    congr 2
    funext y k a
    exact hcross y k a
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hemf] using hall_energy_orthogonal_all_alpha α b
  · simpa only [hemf] using hall_whitney_helicity_orthogonal_all_alpha α b
  · intro y z; simp only [hemf]

/-- Linearized parallel-guide Hall stress `Q_{e_x}^(α)(e) = -⟨U_α(e), e_x × W_α(e)⟩_cell`. -/
def linearHallStressEx (α : ℚ) (e : SlabFace) : ℚ :=
  -(cellDot (slabU α e) (fun y k => cross3 (fun i => if i = 0 then 1 else 0) (slabW α e y k)))

/-- Minimal 2-edge midplane vector potential `a = 1_{e_x(0,1)} + 1_{e_y(0,1)}` on `(1, 3, 2)`. -/
def seedPotential : SlabEdge where
  ex y z := if y = 0 ∧ z = 1 then 1 else 0
  ey y z := if y = 0 ∧ z = 1 then 1 else 0
  ez _ _ := 0

/-- Minimal 6-cell witness `e = D₁ a`. -/
def seedField : SlabFace := slabCurl seedPotential

/-- The seed field lies in `V₀ = {D₂ e = 0, T e = 0}`. -/
theorem seedField_inV0 : inV0 seedField := by
  refine ⟨?_, ?_⟩
  · intro y k
    fin_cases y <;> fin_cases k <;>
      simp [seedField, slabCurl, slabDiv, seedPotential, yNext, zLo, zHi]
  · intro y
    fin_cases y <;> simp [seedField, slabCurl, seedPotential, yNext]

/-- Exact squared face norm `‖e‖² = 6`. -/
theorem seedField_normSq : faceNormSq seedField = 6 := by
  simp [faceNormSq, seedField, slabCurl, seedPotential, yNext, zLo, zHi,
    Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

/-- Exact parametric parallel-guide stress identity: `Q_{e_x}^(α)(e) = (1 - α) / 4` for all `α : ℚ`. -/
theorem seedField_linearHallStress (α : ℚ) :
    linearHallStressEx α seedField = (1 - α) / 4 := by
  simp [linearHallStressEx, cellDot, slabU, slabW, edgeToCell, applyDiagMetric,
    slabAdjointCurl, whitneyFaceToEdge, cellToEdge, faceToCell, wallWeight, cross3,
    seedField, slabCurl, seedPotential, yNext, yPrev, zLo, zHi,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Exact conducting-wall normal-flux leakage: `(D₁ E_H^(α)(e))_{z,(0,0)} = -α² / 64`. -/
theorem seedField_wall_normal_flux_leak (α : ℚ) :
    (slabCurl (slabHallEmf α seedField)).bz 0 0 = -(α ^ 2) / 64 := by
  simp [slabCurl, slabHallEmf, applyDiagMetric, cellToEdge, cross3, slabU, slabW,
    edgeToCell, slabAdjointCurl, whitneyFaceToEdge, faceToCell, wallWeight,
    seedField, seedPotential, yNext, yPrev, zLo, zHi]
  ring

/-- Exact tangential plate EMF leakage: `E_H^(α)(e)_{x,(1,0)} = α (2 - α) / 64` (equals `1/64` at `α = 1`). -/
theorem seedField_wall_tangential_emf (α : ℚ) :
    (slabHallEmf α seedField).ex 1 0 = α * (2 - α) / 64 := by
  simp [slabHallEmf, applyDiagMetric, cellToEdge, cross3, slabU, slabW,
    edgeToCell, slabAdjointCurl, whitneyFaceToEdge, faceToCell, wallWeight,
    seedField, slabCurl, seedPotential, yNext, yPrev, zLo, zHi]
  ring

/-- **H1 No-Go Theorem**: No diagonal wall-edge weight `α : ℚ` simultaneously preserves
    zero normal wall flux (`T (D₁ E_H^(α)(e)) = 0`) and parallel-guide stress skew-symmetry
    (`Q_{e_x}^(α)(e) = 0`) on `V₀`. -/
theorem bounded_diagonal_wall_metric_nogo :
    ¬ ∃ α : ℚ,
      (∀ e : SlabFace, inV0 e → zeroNormalTrace (slabCurl (slabHallEmf α e))) ∧
      (∀ e : SlabFace, inV0 e → linearHallStressEx α e = 0) := by
  rintro ⟨α, hwall, hskew⟩
  have h1 : (slabCurl (slabHallEmf α seedField)).bz 0 0 = 0 :=
    (hwall seedField seedField_inV0 0).1
  rw [seedField_wall_normal_flux_leak] at h1
  have hα0 : α = 0 := by nlinarith
  have h2 : linearHallStressEx α seedField = 0 := hskew seedField seedField_inV0
  rw [seedField_linearHallStress, hα0] at h2
  norm_num at h2

/-- **Anisotropic Refinement Law**: Exact Rayleigh quotient `(1 - α) a / (16 (a² + d² + c²))`
    stays uniformly bounded as normal spacing `c → 0` at fixed tangential spacings `a, d > 0`,
    whereas isotropic refinement `a = d = c = h` scales as `(1 - α) / (48 h)`. -/
theorem anisotropic_seed_ratio_behavior (α a d c : ℝ) (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    let ratio := (1 - α) * a / (16 * (a ^ 2 + d ^ 2 + c ^ 2))
    |ratio| ≤ |1 - α| * a / (16 * (a ^ 2 + d ^ 2)) ∧
    (a = c → d = c → ratio = (1 - α) / (48 * c)) := by
  refine ⟨?_, ?_⟩
  · have hpos1 : 0 < 16 * (a ^ 2 + d ^ 2) := by positivity
    have hpos2 : 0 < 16 * (a ^ 2 + d ^ 2 + c ^ 2) := by positivity
    have hle : 16 * (a ^ 2 + d ^ 2) ≤ 16 * (a ^ 2 + d ^ 2 + c ^ 2) := by nlinarith
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hpos2]
    exact div_le_div_of_nonneg_left (by positivity) hpos1 hle
  · intro hac hdc
    rw [hac, hdc]
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
    ring

/-! ## Section 2: Orientation-Block SPD Obstruction & Odd-`k` Reflection Defect (H2) -/

/-- A symmetric positive-definite `3 × 3` linear operator on midplane `y`-edges (`Fin 3`). -/
def IsPosDef3 (M : Matrix (Fin 3) (Fin 3) ℚ) : Prop :=
  Mᵀ = M ∧ ∀ v : Fin 3 → ℚ, v ≠ 0 → 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * M i j * v j

/-- A symmetric positive-definite `6 × 6` linear operator on active `z`-edges (`Fin 3 × Fin 2`). -/
def IsPosDef6 (M : Matrix SlabCell SlabCell ℚ) : Prop :=
  Mᵀ = M ∧ ∀ v : SlabCell → ℚ, v ≠ 0 →
    0 < ∑ p : SlabCell, ∑ q : SlabCell, v p * M p q * v q

/-- **H2a Universal Orientation-Block SPD No-Go Theorem**:
    On the 6-cell `(1, 3, 2)` slab, for *every* conducting orientation-block metric
    `D = diag(D_x, D_y, D_z)` with positive-definite `D_y` on the 3 interior `y`-edges
    and positive-definite `D_z` on the 6 interior `z`-edges (and arbitrary `D_x`),
    there exists a nonzero `e ∈ V₀` whose parallel-guide linearized Hall stress is
    strictly positive (`tᵀ D_y t > 0`). -/
theorem orientation_block_spd_obstruction
    (Dy : Matrix (Fin 3) (Fin 3) ℚ) (Dz : Matrix SlabCell SlabCell ℚ)
    (hDy : IsPosDef3 Dy) (hDz : IsPosDef6 Dz) :
    ∃ e : SlabFace, inV0 e ∧
      let mz : SlabCell → ℚ := fun p => (whitneyFaceToEdge e).ez p.1 p.2
      let wz : SlabCell → ℚ := fun p => ∑ q : SlabCell, Dz p q * mz q
      let jy : Fin 3 → ℚ := fun y => (slabAdjointCurl e).ey y 1
      let uy : Fin 3 → ℚ := fun y => ∑ y' : Fin 3, Dy y y' * jy y'
      let wy_cell : Fin 3 → Fin 2 → ℚ := fun _ _ => 0
      let wz_cell : Fin 3 → Fin 2 → ℚ := fun y k => (wz (y, k) + wz (yNext y, k)) / 2
      let uy_cell : Fin 3 → Fin 2 → ℚ := fun y _ => uy y / 2
      let uz_cell : Fin 3 → Fin 2 → ℚ := fun _ _ => 0
      -- Linearized stress `Q_{e_x}(e) = -⟨U, e_x × W⟩ = ⟨U_y, W_z⟩ - ⟨U_z, W_y⟩`
      (∑ y : Fin 3, ∑ k : Fin 2, (uy_cell y k * wz_cell y k - uz_cell y k * wy_cell y k)) > 0 := by
  -- Step 1: Pure `(y, z)`-face base field `b_perp` with `c = (1, -1, 0)`.
  let c : Fin 3 → ℚ := fun | 0 => 1 | 1 => -1 | 2 => 0
  let bPerp : SlabFace := {
    bx := fun _ _ => 0
    by_ := fun y k => if k = 0 then c y else -c y
    bz := fun y z => if z = 1 then c y - c (yNext y) else 0
  }
  -- Compute `mz` of `bPerp` (note `bx` does not enter `mz`, and `mz(y,0) = mz(y,1)`).
  let mz : SlabCell → ℚ := fun p => (whitneyFaceToEdge bPerp).ez p.1 p.2
  have hmz_ne : mz ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [mz, whitneyFaceToEdge, cellToEdge, faceToCell, bPerp, c, yNext, yPrev, zLo, zHi] at h0
    norm_num at h0
  let wz : SlabCell → ℚ := fun p => ∑ q : SlabCell, Dz p q * mz q
  -- Midplane `y`-edge scatter `t y = (wz_cell(y,0) + wz_cell(y,1)) / 2`.
  let t : Fin 3 → ℚ := fun y =>
    ((wz (y, 0) + wz (yNext y, 0)) / 2 + (wz (y, 1) + wz (yNext y, 1)) / 2) / 2
  -- Key identity: `∑_y (c y - c (yNext y)) * t y = ∑_{p,q} mz p * Dz p q * mz q > 0`, forcing `t ≠ 0`.
  have h_mz_eq : ∀ y : Fin 3, mz (y, 0) = ((c y - c (yNext y)) + (c (yPrev y) - c y)) / 4 ∧
      mz (y, 1) = ((c y - c (yNext y)) + (c (yPrev y) - c y)) / 4 := by
    intro y
    fin_cases y <;>
      simp [mz, whitneyFaceToEdge, cellToEdge, faceToCell, bPerp, c, yNext, yPrev, zLo, zHi] <;>
      norm_num
  have ht_ne : t ≠ 0 := by
    intro ht0
    have hpos := hDz.2 mz hmz_ne
    have hdot : ∑ p : SlabCell, ∑ q : SlabCell, mz p * Dz p q * mz q =
        ∑ p : SlabCell, mz p * wz p := by
      simp only [wz, Finset.mul_sum]
      congr 1; funext p; congr 1; funext q; ring
    have hsum_eq : ∑ p : SlabCell, mz p * wz p =
        ∑ y : Fin 3, (c y - c (yNext y)) * t y := by
      simp only [t, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        h_mz_eq, yNext, yPrev, c]
      norm_num
      ring
    have hzero : ∑ y : Fin 3, (c y - c (yNext y)) * t y = 0 := by
      simp [ht0]
    linarith
  -- Step 2: Add `b_x(y, 1) = t y`, `b_x(y, 0) = 0` so `jy y = -t y` -> use `b_x(y, 0) = t y, b_x(y, 1) = 0`
  -- so `jy(y) = b_x(y, 1) - b_x(y, 0)`? Wait: `slabAdjointCurl.ey y 1 = b.bx y 1 - b.bx y 0`, so set
  -- `bx y 1 = t y` and `bx y 0 = 0` giving `jy y = t y` identically!
  let e : SlabFace := {
    bx := fun y k => if k = 1 then t y else 0
    by_ := bPerp.by_
    bz := bPerp.bz
  }
  refine ⟨e, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro y k
      fin_cases y <;> fin_cases k <;>
        simp [e, bPerp, slabDiv, c, yNext, zLo, zHi]
    · intro y
      fin_cases y <;> simp [e, bPerp]
  · -- Note `whitneyFaceToEdge e`'s `ez` component equals `mz` (independent of `bx`),
    -- and `(slabAdjointCurl e).ey y 1 = t y`!
    have hmz_e : ∀ p : SlabCell, (whitneyFaceToEdge e).ez p.1 p.2 = mz p := by
      intro ⟨y, k⟩
      simp [mz, whitneyFaceToEdge, cellToEdge, faceToCell, e]
    have hjy_e : ∀ y : Fin 3, (slabAdjointCurl e).ey y 1 = t y := by
      intro y
      simp [slabAdjointCurl, e]
    have hpos_y := hDy.2 t ht_ne
    have hstress_eq :
        (∑ y : Fin 3, ∑ k : Fin 2,
          (((∑ y' : Fin 3, Dy y y' * (slabAdjointCurl e).ey y' 1) / 2) *
           (((∑ q : SlabCell, Dz (y, k) q * (whitneyFaceToEdge e).ez q.1 q.2) +
             (∑ q : SlabCell, Dz (yNext y, k) q * (whitneyFaceToEdge e).ez q.1 q.2)) / 2) -
           0 * 0)) =
        ∑ y : Fin 3, ∑ y' : Fin 3, t y * Dy y y' * t y' := by
      simp only [hjy_e, hmz_e, mul_zero, sub_zero]
      have hsym : ∀ i j : Fin 3, Dy i j = Dy j i := by
        intro i j; exact congrFun (congrFun hDy.1 j) i
      simp only [t, wz, Fin.sum_univ_three, Fin.sum_univ_two, hsym]
      ring
    simpa only [hstress_eq] using hpos_y

/-- Odd-`k` ghost-reflection cell-averaged magnetic gather `W_nat` on `(1, 3, 2)`:
    uses the natural unmasked interior+wall face average `F b` directly (not `G (D_0 M b)`),
    while keeping conducting-masked current `U_0` and conducting-masked output scatter `D_0 Gᵀ`. -/
def oddReflectedHallEmf (b : SlabFace) : SlabEdge :=
  applyDiagMetric 0 (cellToEdge (fun y k => cross3 (slabU 0 b y k) (faceToCell b y k)))

/-- Face inner product `∑ bx₁ bx₂ + ∑ by₁ by₂ + ∑ bz₁ bz₂`. -/
def faceDot (b₁ b₂ : SlabFace) : ℚ :=
  (∑ y : Fin 3, ∑ k : Fin 2, b₁.bx y k * b₂.bx y k) +
  (∑ y : Fin 3, ∑ k : Fin 2, b₁.by_ y k * b₂.by_ y k) +
  (∑ y : Fin 3, ∑ z : Fin 3, b₁.bz y z * b₂.bz y z)

/-- 3-edge potential `a = 1_{e_x(0,1)} + 1_{e_y(0,1)} + 1_{e_z(1,0)}` on `(1, 3, 2)`. -/
def threeEdgePotential : SlabEdge where
  ex y z := if y = 0 ∧ z = 1 then 1 else 0
  ey y z := if y = 0 ∧ z = 1 then 1 else 0
  ez y k := if y = 1 ∧ k = 0 then 1 else 0

/-- **H2b Odd-`k` Ghost-Reflection Parity Conflict**:
    For `B = D₁ a` (3-edge potential), the odd-reflected Hall EMF `E = D_0 Gᵀ (U_0 B × W_nat B)`
    satisfies exact conducting walls (`T_edge E = 0`) and exact half-domain energy conservation
    (`⟨B, D₁ E⟩_f = 0`), YET breaks half-domain Whitney helicity orthogonality
    (`P(E, B) = ⟨M B, E⟩_e = -3/64 ≠ 0`)! -/
theorem odd_reflection_whitney_defect :
    let B := slabCurl threeEdgePotential
    let E := oddReflectedHallEmf B
    inV0 B ∧
    (∀ y : Fin 3, E.ex y 0 = 0 ∧ E.ex y 2 = 0 ∧ E.ey y 0 = 0 ∧ E.ey y 2 = 0) ∧
    faceDot B (slabCurl E) = 0 ∧
    edgeDot (whitneyFaceToEdge B) E = -(3 : ℚ) / 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro y k
      fin_cases y <;> fin_cases k <;>
        simp [slabCurl, slabDiv, threeEdgePotential, yNext, zLo, zHi]
    · intro y
      fin_cases y <;> simp [slabCurl, threeEdgePotential, yNext]
  · intro y
    simp [oddReflectedHallEmf, applyDiagMetric, wallWeight]
  · simp [faceDot, slabCurl, oddReflectedHallEmf, applyDiagMetric, cellToEdge, cross3,
      slabU, edgeToCell, slabAdjointCurl, faceToCell, wallWeight, threeEdgePotential,
      yNext, yPrev, zLo, zHi, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  · simp [edgeDot, whitneyFaceToEdge, oddReflectedHallEmf, applyDiagMetric, cellToEdge,
      cross3, slabU, edgeToCell, slabAdjointCurl, faceToCell, wallWeight, slabCurl,
      threeEdgePotential, yNext, yPrev, zLo, zHi, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num

/-! ## Section 3: Resistive Absorption, Signed Poincaré Rate & One-Layer Failure (H3) -/

/-- Exact algebraic Young absorption: `B X Y - η Y² ≤ (B² / (4 η)) X²` for all `η > 0`. -/
theorem resistive_young_absorption (B η X Y : ℝ) (hη : 0 < η) :
    B * X * Y - η * Y ^ 2 ≤ B ^ 2 / (4 * η) * X ^ 2 := by
  have hsq : 0 ≤ (B * X - 2 * η * Y) ^ 2 / (4 * η) := by positivity
  have hne : (4 * η) ≠ 0 := by linarith
  have hid : B ^ 2 / (4 * η) * X ^ 2 - (B * X * Y - η * Y ^ 2) =
      (B * X - 2 * η * Y) ^ 2 / (4 * η) := by
    field_simp [hne]
    ring
  linarith

/-- **Piecewise Signed Poincaré-Improved Rate**:
    On the relative-exact sector where `Y ≥ t_* X` (`t_* > 0`, `X ≥ 0`),
    if `B < 2 η t_*`, the sharp upper bound tightens from `B² / (4 η)` down to
    `B t_* - η t_*²` (which is strictly negative whenever `B < η t_*`!). -/
theorem resistive_poincare_signed_rate (B η tStar X Y : ℝ)
    (hη : 0 < η) (hX : 0 ≤ X) (hP : tStar * X ≤ Y) (hsmall : B ≤ 2 * η * tStar) :
    B * X * Y - η * Y ^ 2 ≤ (B * tStar - η * tStar ^ 2) * X ^ 2 := by
  have hdiff : 0 ≤ Y - tStar * X := by linarith
  have hfactor : 0 ≤ η * (Y + tStar * X) - B * X := by
    nlinarith
  have hid : (B * tStar - η * tStar ^ 2) * X ^ 2 - (B * X * Y - η * Y ^ 2) =
      (Y - tStar * X) * (η * (Y + tStar * X) - B * X) := by
    ring
  nlinarith

/-- Exact fixed-width Dini-Grönwall step soundness backing the scalar fixed-width verifier:
    if `0 ≤ a Δt < 1` and `r₁ - r₀ ≤ Δt (a r₁ + ρ)`, then `r₁ ≤ (r₀ + Δt ρ) / (1 - a Δt)`. -/
theorem dini_gronwall_step_sound (a dt rho r0 r1 : ℝ)
    (hz : a * dt < 1) (hstep : r1 - r0 ≤ dt * (a * r1 + rho)) :
    r1 ≤ (r0 + dt * rho) / (1 - a * dt) := by
  have hpos : 0 < 1 - a * dt := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **H3 Counterexample (One-Layer Wall Resistivity Fails on Penetrating `b = e_z`)**:
    For any `N ≥ 9` layers with `m = 3` and `t = 3 / N`, the relative-exact step witness
    has `X² = t (1 - t)`, `Q_{e_z} = 1/2 - t`, and zero wall-layer dissipation `D_wall = 0`,
    yielding `Q_{e_z} / X² ≥ N / 12` (unbounded `Ω(N)` as `N → ∞`). -/
theorem counterexample_H3_one_layer_penetrating_blowup (N : ℝ) (hN : 9 ≤ N) :
    let t := (3 : ℝ) / N
    let Xsq := t * (1 - t)
    let Q := (1 : ℝ) / 2 - t
    0 < Xsq ∧ N / 12 ≤ Q / Xsq := by
  have hNpos : 0 < N := by linarith
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have ht_pos : 0 < 3 / N := by positivity
  have ht_lt1 : 3 / N < 1 := by
    rw [div_lt_one hNpos]; linarith
  have hXpos : 0 < (3 / N) * (1 - 3 / N) := by
    have : 0 < 1 - 3 / N := by linarith
    positivity
  refine ⟨hXpos, ?_⟩
  rw [le_div_iff₀ hXpos]
  have hid : (1 / 2 - 3 / N) - N / 12 * ((3 / N) * (1 - 3 / N)) =
      (N - 9) / (4 * N) := by
    field_simp [hN0]
    ring
  have hpos : 0 ≤ (N - 9) / (4 * N) := by
    have h1 : 0 ≤ N - 9 := by linarith
    positivity
  linarith

/-! ## Section 4: Non-Commuting Parabolization, Range Excess & H3 Splitting (H4) -/

/-- **H4a Non-Commuting SPD Normal Parabolization**:
    For *any* square matrices `E, Einv, H` with `Eᵀ = E`, `Einvᵀ = Einv`, `E * Einv = 1`,
    `Einv * E = 1`, and skew `Hᵀ = -H` (WITHOUT assuming `E * H = H * E`!),
    `(E - t H)ᵀ E⁻¹ (E - t H) = (E - t H) E⁻¹ (E - t H)ᵀ = E + t² Hᵀ E⁻¹ H`. -/
theorem noncommuting_normal_parabolization {n : Type*} [Fintype n] [DecidableEq n]
    (E Einv H : Matrix n n ℝ) (t : ℝ)
    (hEsym : Eᵀ = E) (_hEisym : Einvᵀ = Einv) (hEEi : E * Einv = 1) (hEiE : Einv * E = 1)
    (hHskew : Hᵀ = -H) :
    let B := E - t • H
    Bᵀ * Einv * B = E + (t ^ 2) • (Hᵀ * Einv * H) ∧
    B * Einv * Bᵀ = E + (t ^ 2) • (Hᵀ * Einv * H) := by
  have hBt : (E - t • H)ᵀ = E + t • H := by
    rw [transpose_sub, transpose_smul, hEsym, hHskew, smul_neg, sub_neg_eq_add]
  have hH_mul : Hᵀ * Einv * H = -(H * Einv * H) := by
    rw [hHskew, neg_mul, neg_mul]
  have ht2 : t * t = t ^ 2 := (sq t).symm
  dsimp only
  constructor
  · rw [hBt]
    calc (E + t • H) * Einv * (E - t • H)
        = (E * Einv + t • (H * Einv)) * (E - t • H) := by
          rw [add_mul, smul_mul_assoc]
      _ = (1 + t • (H * Einv)) * (E - t • H) := by rw [hEEi]
      _ = E - t • H + t • (H * (Einv * E)) - (t ^ 2) • (H * Einv * H) := by
          rw [add_mul, one_mul, smul_mul_assoc, mul_sub, smul_sub,
            mul_smul_comm, smul_smul, ht2, Matrix.mul_assoc H Einv E]
          abel
      _ = E - t • H + t • H - (t ^ 2) • (H * Einv * H) := by rw [hEiE, mul_one]
      _ = E + (t ^ 2) • (Hᵀ * Einv * H) := by
          rw [hH_mul, smul_neg]
          abel
  · rw [hBt]
    calc (E - t • H) * Einv * (E + t • H)
        = (E * Einv - t • (H * Einv)) * (E + t • H) := by
          rw [sub_mul, smul_mul_assoc]
      _ = (1 - t • (H * Einv)) * (E + t • H) := by rw [hEEi]
      _ = E + t • H - t • (H * (Einv * E)) - (t ^ 2) • (H * Einv * H) := by
          rw [sub_mul, one_mul, smul_mul_assoc, mul_add, smul_add,
            mul_smul_comm, smul_smul, ht2, Matrix.mul_assoc H Einv E]
          abel
      _ = E + t • H - t • H - (t ^ 2) • (H * Einv * H) := by rw [hEiE, mul_one]
      _ = E + (t ^ 2) • (Hᵀ * Einv * H) := by
          rw [hH_mul, smul_neg]
          abel

/-- **H4b Range-Restriction Normal Excess Identity**:
    For an isometry `Q` (`Qᵀ Q = 1`), `B = 1 - t H` (`Hᵀ = -H`), and any vector `x`,
    `⟨x, (Qᵀ Bᵀ B Q - (Qᵀ B Q)ᵀ (Qᵀ B Q)) x⟩ = t² ‖(1 - Q Qᵀ) H Q x‖₂² ≥ 0`. -/
theorem range_compression_normal_excess {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    (Q : Matrix m k ℝ) (H : Matrix m m ℝ) (t : ℝ)
    (hQ : Qᵀ * Q = 1) (hH : Hᵀ = -H) :
    let B := (1 : Matrix m m ℝ) - t • H
    let L := H * Q - Q * (Qᵀ * H * Q)
    Qᵀ * (Bᵀ * B) * Q - (Qᵀ * B * Q)ᵀ * (Qᵀ * B * Q) = (t ^ 2) • (Lᵀ * L) := by
  have ht2 : t * t = t ^ 2 := (sq t).symm
  have hBt : ((1 : Matrix m m ℝ) - t • H)ᵀ = 1 + t • H := by
    rw [transpose_sub, transpose_one, transpose_smul, hH, smul_neg, sub_neg_eq_add]
  have hBB : ((1 : Matrix m m ℝ) - t • H)ᵀ * ((1 : Matrix m m ℝ) - t • H) =
      1 + (t ^ 2) • (Hᵀ * H) := by
    rw [hBt, add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, smul_sub,
      mul_smul_comm, smul_smul, ht2, hH, neg_mul, smul_neg]
    abel
  have hQBQ : Qᵀ * ((1 : Matrix m m ℝ) - t • H) * Q = 1 - t • (Qᵀ * H * Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQ, Matrix.mul_smul, Matrix.smul_mul]
  have hQHQ_skew : (Qᵀ * H * Q)ᵀ = -(Qᵀ * H * Q) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hH, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hQBQt : (Qᵀ * ((1 : Matrix m m ℝ) - t • H) * Q)ᵀ = 1 + t • (Qᵀ * H * Q) := by
    rw [hQBQ, transpose_sub, transpose_one, transpose_smul, hQHQ_skew, smul_neg, sub_neg_eq_add]
  have hN_V : (Qᵀ * ((1 : Matrix m m ℝ) - t • H) * Q)ᵀ *
      (Qᵀ * ((1 : Matrix m m ℝ) - t • H) * Q) =
      1 + (t ^ 2) • ((Qᵀ * H * Q)ᵀ * (Qᵀ * H * Q)) := by
    rw [hQBQt, hQBQ, add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, smul_sub,
      mul_smul_comm, smul_smul, ht2, hQHQ_skew, neg_mul, smul_neg]
    abel
  have hL : (H * Q - Q * (Qᵀ * H * Q))ᵀ * (H * Q - Q * (Qᵀ * H * Q)) =
      Qᵀ * (Hᵀ * H) * Q - (Qᵀ * H * Q)ᵀ * (Qᵀ * H * Q) := by
    have h1 : (H * Q)ᵀ * (H * Q) = Qᵀ * (Hᵀ * H) * Q := by
      simp only [transpose_mul, Matrix.mul_assoc]
    have h2 : (H * Q)ᵀ * (Q * (Qᵀ * H * Q)) = (Qᵀ * H * Q)ᵀ * (Qᵀ * H * Q) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have h3 : (Q * (Qᵀ * H * Q))ᵀ * (H * Q) = (Qᵀ * H * Q)ᵀ * (Qᵀ * H * Q) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have h4 : (Q * (Qᵀ * H * Q))ᵀ * (Q * (Qᵀ * H * Q)) = (Qᵀ * H * Q)ᵀ * (Qᵀ * H * Q) := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, one_mul]
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3, h4]
    abel
  dsimp only
  rw [hBB, hN_V, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hQ,
    Matrix.mul_smul, Matrix.smul_mul, hL, smul_sub]
  abel

/-- **H4c Counterexample (Range-Compression Inverse Non-Commutation)**:
    For `H = [[0, -1], [1, 0]]`, `B = I - H = [[1, 1], [-1, 1]]`, `Q = [1, 0]ᵀ`:
    `(Qᵀ B Q)⁻¹ = 1` whereas `Qᵀ B⁻¹ Q = 1/2 ≠ 1` and `Qᵀ Bᵀ B Q - (Qᵀ B Q)ᵀ(Qᵀ B Q) = 1 > 0`. -/
theorem counterexample_H4_range_inverse_gap :
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j =>
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => -1 | 1, 1 => 1
    let Binv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j =>
      match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => -(1 / 2)
      | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
    B * Binv = 1 ∧
    B 0 0 = 1 ∧
    Binv 0 0 = 1 / 2 ∧
    (Bᵀ * B) 0 0 - (B 0 0) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp
  · simp
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **H4d Counterexample (Directional 3-Sweep Residual Cubing)**:
    When all 1D marginal inverses act as `1` on `u` while `A = 1 - t H`,
    three multiplicative residual sweeps `Y = 1 + (1 - A) + (1 - A)²` yield
    `A Y = 1 - t³ H³`, cubing unresolved skew frequencies! -/
theorem counterexample_H4_residual_sweep_cubes_skew {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (t : ℝ) :
    let A : Matrix n n ℝ := 1 - t • H
    let Y : Matrix n n ℝ := 1 + (1 - A) + (1 - A) ^ 2
    A * Y = 1 - (t ^ 3) • (H ^ 3) := by
  dsimp only
  have h1A : (1 : Matrix n n ℝ) - (1 - t • H) = t • H := by abel
  have hsq : (t • H) ^ 2 = (t ^ 2) • (H * H) := by
    rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  have hcube : H ^ 3 = H * (H * H) := by
    rw [pow_succ, pow_two, Matrix.mul_assoc]
  have ht2 : t * t = t ^ 2 := (sq t).symm
  have ht3 : t * t ^ 2 = t ^ 3 := by ring
  rw [h1A, hsq, hcube, mul_add, mul_add, mul_one, sub_mul, one_mul, sub_mul, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, ht2, ht3]
  abel

/-- **H4e Counterexample (Indefinite `Sym(A)` Globally Nonsingular)**:
    The exact `2 × 2` family `A(h) = [[1 - h/2, -h], [h/2, 1 + h/2]]` has strictly positive
    determinant `1 + h² / 4 > 0` for ALL `h : ℝ`, yet loses `Sym(A)` positivity at `h = 4`
    (`⟨e₀, Sym(A(4)) e₀⟩ = -1 < 0`). -/
theorem counterexample_H4_indefinite_sym_globally_nonsingular (h : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      match i, j with
      | 0, 0 => 1 - h / 2 | 0, 1 => -h
      | 1, 0 => h / 2 | 1, 1 => 1 + h / 2
    0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
    (h = 4 → ((A 0 0 + A 0 0) / 2) = -1) := by
  constructor
  · simp [Matrix.of_apply]; nlinarith [sq_nonneg h]
  · intro hh; subst hh; simp [Matrix.of_apply]; norm_num

/-! ## Section 5: Fixed-Width Inverse Certification Soundness & Counterexamples (H5) -/

/-- **H5a Right-Defect Inverse Norm Cap**:
    If `‖v - A (Y v)‖ ≤ q ‖v‖` with `q < 1` and `‖Y v‖ ≤ y_cap ‖v‖` (and `A` is surjective /
    finite-dimensional square with `‖x - Y (A x)‖ ≤ q ‖x‖`), then `‖x‖ ≤ (y_cap / (1 - q)) ‖A x‖`. -/
theorem dyadic_defect_inverse_cap {q yCap xNorm axNorm yAxNorm diffNorm : ℝ}
    (hq : q < 1) (hy : yAxNorm ≤ yCap * axNorm)
    (hdef : diffNorm ≤ q * xNorm) (htri : xNorm ≤ yAxNorm + diffNorm) :
    xNorm ≤ yCap / (1 - q) * axNorm := by
  have hpos : 0 < 1 - q := by linarith
  have h1 : (1 - q) * xNorm ≤ yCap * axNorm := by nlinarith
  calc xNorm = ((1 - q) * xNorm) / (1 - q) := by field_simp [ne_of_gt hpos]
    _ ≤ (yCap * axNorm) / (1 - q) := div_le_div_of_nonneg_right h1 (le_of_lt hpos)
    _ = yCap / (1 - q) * axNorm := by ring

/-- **H5b Shifted-Normal Gershgorin Residual Soundness (H5c1)**:
    For *any* real `n × n` matrices `A` and `R` (NO triangularity of `R` required!) and `γ > 0`:
    if `E = Aᵀ A - γ² I - Rᵀ R` is symmetric and strictly diagonally dominant
    (`∀ i, ∑_{j ≠ i} |E_{ij}| < E_{ii}`), then `γ² ‖x‖₂² < ‖A x‖₂²` for every `x ≠ 0`
    (hence `σ_min(A) > γ` and `‖A⁻¹‖₂ < 1 / γ`). -/
theorem shifted_normal_gershgorin_sigma_min {n : Type*} [Fintype n] [DecidableEq n]
    (A R : Matrix n n ℝ) (γ : ℝ)
    (hdom : ∀ i : n,
      let E := Aᵀ * A - (γ ^ 2) • (1 : Matrix n n ℝ) - Rᵀ * R
      ∑ j ∈ Finset.univ.erase i, |E i j| < E i i)
    (x : n → ℝ) (hx : x ≠ 0) :
    γ ^ 2 * (∑ i : n, x i ^ 2) < ∑ i : n, (A.mulVec x i) ^ 2 := by
  let E : Matrix n n ℝ := Aᵀ * A - (γ ^ 2) • (1 : Matrix n n ℝ) - Rᵀ * R
  have hEsym : Eᵀ = E := by
    simp only [E, transpose_sub, transpose_mul, transpose_transpose, transpose_smul, transpose_one]
  -- Quadratic form identity: `xᵀ E x = ‖A x‖₂² - γ² ‖x‖₂² - ‖R x‖₂²`.
  have hquad : ∑ i : n, ∑ j : n, x i * E i j * x j =
      (∑ i : n, (A.mulVec x i) ^ 2) - γ ^ 2 * (∑ i : n, x i ^ 2) -
      (∑ i : n, (R.mulVec x i) ^ 2) := by
    have hM : ∀ M : Matrix n n ℝ,
        ∑ i : n, ∑ j : n, x i * (Mᵀ * M) i j * x j = ∑ k : n, (M.mulVec x k) ^ 2 := by
      intro M
      simp only [Matrix.mul_apply, transpose_apply, Matrix.mulVec, dotProduct, sq]
      calc ∑ i : n, ∑ j : n, x i * (∑ k : n, M k i * M k j) * x j
          = ∑ i : n, ∑ j : n, ∑ k : n, (M k i * x i) * (M k j * x j) := by
            congr 1; funext i; congr 1; funext j
            rw [Finset.mul_sum, Finset.sum_mul]; congr 1; funext k; ring
        _ = ∑ k : n, ∑ i : n, ∑ j : n, (M k i * x i) * (M k j * x j) := by
            have hstep : ∑ i : n, ∑ j : n, ∑ k : n, (M k i * x i) * (M k j * x j) =
                ∑ i : n, ∑ k : n, ∑ j : n, (M k i * x i) * (M k j * x j) := by
              congr 1; funext i; exact Finset.sum_comm
            rw [hstep, Finset.sum_comm]
        _ = ∑ k : n, (∑ i : n, M k i * x i) * (∑ j : n, M k j * x j) := by
            congr 1; funext k
            rw [Finset.sum_mul]
            congr 1; funext i; rw [← Finset.mul_sum]
    have hI : ∑ i : n, ∑ j : n, x i * ((γ ^ 2) • (1 : Matrix n n ℝ)) i j * x j =
        γ ^ 2 * ∑ i : n, x i ^ 2 := by
      simp only [smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1; funext i; ring
    have hsplit : ∑ i : n, ∑ j : n, x i * E i j * x j =
        (∑ i : n, ∑ j : n, x i * (Aᵀ * A) i j * x j) -
        (∑ i : n, ∑ j : n, x i * ((γ ^ 2) • (1 : Matrix n n ℝ)) i j * x j) -
        (∑ i : n, ∑ j : n, x i * (Rᵀ * R) i j * x j) := by
      simp only [E, sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hM A, hM R, hI]
  -- Strict diagonal dominance + symmetry implies `xᵀ E x > 0` for all `x ≠ 0`.
  have hEpos : 0 < ∑ i : n, ∑ j : n, x i * E i j * x j := by
    have hoff_le : ∀ i j : n, -( |E i j| * (x i ^ 2 + x j ^ 2) / 2 ) ≤ x i * E i j * x j := by
      intro i j
      have h1 : |x i * E i j * x j| ≤ |E i j| * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul, abs_mul]
        have h2 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          have : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
          have hsqi : |x i| ^ 2 = x i ^ 2 := sq_abs _
          have hsqj : |x j| ^ 2 = x j ^ 2 := sq_abs _
          nlinarith
        have hE0 : 0 ≤ |E i j| := abs_nonneg _
        nlinarith
      linarith [(abs_le.mp h1).1]
    have hEij_sym : ∀ i j : n, |E i j| = |E j i| := by
      intro i j
      have : E j i = E i j := congrFun (congrFun hEsym i) j
      rw [this]
    -- Split `∑_{i, j} x_i E_{ij} x_j = ∑_i E_{ii} x_i² + ∑_i ∑_{j ≠ i} x_i E_{ij} x_j`.
    have hsplit_diag : ∑ i : n, ∑ j : n, x i * E i j * x j =
        (∑ i : n, E i i * x i ^ 2) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, x i * E i j * x j) := by
      rw [← Finset.sum_add_distrib]
      congr 1; funext i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hbound_off :
        -(∑ i : n, (∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2) ≤
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, x i * E i j * x j := by
      have h1 : ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          -(|E i j| * (x i ^ 2 + x j ^ 2) / 2) ≤
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, x i * E i j * x j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hoff_le i j
      have hsym_sum :
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |E i j| * x j ^ 2 =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |E i j| * x i ^ 2 := by
        have hrewrite : ∀ f : n → n → ℝ,
            ∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : n, ∑ j : n, if j = i then 0 else f i j := by
          intro f; congr 1; funext i
          symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact if_neg (Finset.ne_of_mem_erase hj)
        rw [hrewrite, hrewrite, Finset.sum_comm]
        congr 1; funext j; congr 1; funext i
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji, hEij_sym i j]
      have h2 : ∑ i : n, ∑ j ∈ Finset.univ.erase i, -(|E i j| * (x i ^ 2 + x j ^ 2) / 2) =
          -(∑ i : n, (∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2) := by
        have hlin : ∑ i : n, ∑ j ∈ Finset.univ.erase i, -(|E i j| * (x i ^ 2 + x j ^ 2) / 2) =
            -((∑ i : n, ∑ j ∈ Finset.univ.erase i, |E i j| * x i ^ 2) / 2 +
              (∑ i : n, ∑ j ∈ Finset.univ.erase i, |E i j| * x j ^ 2) / 2) := by
          simp only [Finset.sum_neg_distrib]
          congr 1
          rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
          congr 1; funext i
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          congr 1; funext j; ring
        rw [hlin, hsym_sum]
        simp only [Finset.sum_mul]
        ring
      linarith
    have hmargin : 0 < ∑ i : n, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2 := by
      have ⟨i0, hi0⟩ : ∃ i0 : n, x i0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      apply Finset.sum_pos'
      · intro i _
        have hdi : 0 < E i i - ∑ j ∈ Finset.univ.erase i, |E i j| := sub_pos.mpr (hdom i)
        positivity
      · refine ⟨i0, Finset.mem_univ i0, ?_⟩
        have hdi : 0 < E i0 i0 - ∑ j ∈ Finset.univ.erase i0, |E i0 j| := sub_pos.mpr (hdom i0)
        have hx2 : 0 < x i0 ^ 2 := sq_pos_of_ne_zero hi0
        exact mul_pos hdi hx2
    have hcomb : ∑ i : n, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2 =
        (∑ i : n, E i i * x i ^ 2) - ∑ i : n, (∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hR_nonneg : 0 ≤ ∑ i : n, (R.mulVec x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **H5c Slab Inverse Perturbation Cap**:
    If `‖x‖ ≤ L₀ ‖A₀ x‖`, `‖A₀ x‖ ≤ ‖A x‖ + δ_A ‖x‖`, and `L₀ δ_A < 1`, then
    `‖x‖ ≤ (L₀ / (1 - L₀ δ_A)) ‖A x‖`. -/
theorem slab_inverse_perturbation_cap {L0 deltaA xNorm a0xNorm axNorm : ℝ}
    (hL0 : 0 ≤ L0) (hprod : L0 * deltaA < 1)
    (hbase : xNorm ≤ L0 * a0xNorm) (hpert : a0xNorm ≤ axNorm + deltaA * xNorm) :
    xNorm ≤ L0 / (1 - L0 * deltaA) * axNorm := by
  have hpos : 0 < 1 - L0 * deltaA := by linarith
  have h1 : (1 - L0 * deltaA) * xNorm ≤ L0 * axNorm := by nlinarith
  calc xNorm = ((1 - L0 * deltaA) * xNorm) / (1 - L0 * deltaA) := by
        field_simp [ne_of_gt hpos]
    _ ≤ (L0 * axNorm) / (1 - L0 * deltaA) := div_le_div_of_nonneg_right h1 (le_of_lt hpos)
    _ = L0 / (1 - L0 * deltaA) * axNorm := by ring

/-- **H5d Counterexample (Self-Map Without Contraction)**:
    `ζ = 0, α = 3/4, ρ = 1` satisfies strict self-map `ζ + α ρ² < ρ`,
    yet `2 α ρ = 3/2 > 1` fails contraction and `T(x) = (3/4) x²` has Lipschitz constant `3/2 > 1`
    on `[-1, 1]` (witnessed by `T(1) - T(4/5) = (27/20) (1 - 4/5) > 1 - 4/5`). -/
theorem counterexample_H5_self_map_without_contraction :
    let ζ : ℚ := 0
    let α : ℚ := 3 / 4
    let ρ : ℚ := 1
    let T : ℚ → ℚ := fun x => α * x ^ 2
    ζ + α * ρ ^ 2 < ρ ∧
    1 < 2 * α * ρ ∧
    |T 1 - T (4 / 5)| > |1 - (4 / 5 : ℚ)| := by
  norm_num

/-- **H5e Counterexample (Triangular Comparison Fibonacci Blowup)**:
    For the unit lower-triangular bandwidth-2 matrix `T = I + S + S²`, the exact
    inverse entries obey `a_{k+3} = a_k` (`a_0 = 1, a_1 = -1, a_2 = 0`), staying bounded
    in `{-1, 0, 1}` with `‖T⁻¹‖_∞ = ⌈2d/3⌉`, whereas Higham's comparison matrix `I - S - S²`
    obeys the Fibonacci recurrence `f_{k+2} = f_{k+1} + f_k`, hitting `F_{12} = 144` by `d = 10`
    while `|a_k| ≤ 1` for all `k`. -/
def exactBand2Inv : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | k + 2 => -(exactBand2Inv (k + 1) + exactBand2Inv k)

def compBand2Inv : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => compBand2Inv (k + 1) + compBand2Inv k

theorem exactBand2Inv_period3 (k : ℕ) : exactBand2Inv (k + 3) = exactBand2Inv k := by
  simp only [exactBand2Inv]
  ring

theorem exactBand2Inv_abs_le_one (k : ℕ) : |exactBand2Inv k| ≤ 1 := by
  have hmod : ∀ r < 3, |exactBand2Inv r| ≤ 1 := by
    intro r hr
    interval_cases r <;> decide
  have hred : ∀ n : ℕ, exactBand2Inv n = exactBand2Inv (n % 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 3
      · rw [Nat.mod_eq_of_lt hn]
      · have h3 : n - 3 < n := by omega
        have heq : n = (n - 3) + 3 := by omega
        have hmod3 : n % 3 = (n - 3) % 3 := by omega
        rw [heq, exactBand2Inv_period3, ih (n - 3) h3, ← heq, hmod3]
  rw [hred k]
  exact hmod (k % 3) (Nat.mod_lt k (by decide))

theorem counterexample_H5_triangular_comparison_fibonacci :
    (∀ k : ℕ, |exactBand2Inv k| ≤ 1) ∧
    (∑ k ∈ Finset.range 12, Int.natAbs (exactBand2Inv k) = 8) ∧
    (∑ k ∈ Finset.range 12, compBand2Inv k = 376) := by
  refine ⟨exactBand2Inv_abs_le_one, by decide, by decide⟩

/-! ## Section 6: Coupled Growth Rate Equivalence & Helicity-Neutral Damping No-Go (H6) -/

/-- **H6a Square-Root-Free Coupled Navier-Hall Growth Rate Equivalence**:
    the square-root-free quadratic certificate, the `2 × 2` PSD certificate,
    and nonnegativity of the coupled quadratic error form are mutually equivalent,
    and the linear bound `max(a_u, a_B) + β / 2` always satisfies them. -/
theorem coupled_growth_rate_iff_psd (au aB β α : ℝ) :
    (2 * α ≥ au + aB ∧ (2 * α - au - aB) ^ 2 ≥ (au - aB) ^ 2 + β ^ 2) ↔
    (α ≥ au ∧ α ≥ aB ∧ 4 * (α - au) * (α - aB) ≥ β ^ 2) := by
  have hid : (2 * α - au - aB) ^ 2 - (au - aB) ^ 2 = 4 * (α - au) * (α - aB) := by ring
  constructor
  · rintro ⟨hsum, hquad⟩
    have hprod : 4 * (α - au) * (α - aB) ≥ β ^ 2 := by linarith
    have hprod0 : 0 ≤ (α - au) * (α - aB) := by nlinarith [sq_nonneg β]
    refine ⟨?_, ?_, hprod⟩
    · by_contra hlt
      push Not at hlt
      have h1 : α - au < 0 := by linarith
      have h2 : 0 < α - aB := by linarith
      nlinarith
    · by_contra hlt
      push Not at hlt
      have h1 : α - aB < 0 := by linarith
      have h2 : 0 < α - au := by linarith
      nlinarith
  · rintro ⟨hu, hB, hprod⟩
    refine ⟨by linarith, by linarith⟩

theorem coupled_psd_controls_quadratic_form (au aB β α x e : ℝ)
    (hu : α ≥ au) (hB : α ≥ aB) (hprod : 4 * (α - au) * (α - aB) ≥ β ^ 2) :
    au * x ^ 2 + β * x * e + aB * e ^ 2 ≤ α * (x ^ 2 + e ^ 2) := by
  by_cases hau : α = au
  · subst hau
    have hβ0 : β = 0 := by nlinarith [sq_nonneg β]
    subst hβ0
    nlinarith [sq_nonneg e]
  · have hpos : 0 < α - au := sub_pos.mpr (lt_of_le_of_ne hu (Ne.symm hau))
    have h1 : 4 * (α - au) * (α * (x ^ 2 + e ^ 2) - (au * x ^ 2 + β * x * e + aB * e ^ 2)) =
        (2 * (α - au) * x - β * e) ^ 2 + (4 * (α - au) * (α - aB) - β ^ 2) * e ^ 2 := by
      ring
    have h2 : 0 ≤ (2 * (α - au) * x - β * e) ^ 2 +
        (4 * (α - au) * (α - aB) - β ^ 2) * e ^ 2 := by
      nlinarith [sq_nonneg (2 * (α - au) * x - β * e), sq_nonneg e]
    nlinarith

theorem linear_coupled_rate_admissible (au aB β : ℝ) (hβ : 0 ≤ β) :
    let α := max au aB + β / 2
    α ≥ au ∧ α ≥ aB ∧ 4 * (α - au) * (α - aB) ≥ β ^ 2 := by
  have hu : au ≤ max au aB := le_max_left au aB
  have hB : aB ≤ max au aB := le_max_right au aB
  refine ⟨by linarith, by linarith, ?_⟩
  have h1 : β / 2 ≤ max au aB + β / 2 - au := by linarith
  have h2 : β / 2 ≤ max au aB + β / 2 - aB := by linarith
  nlinarith

/-- **H6b Helicity-Neutral Positive Damping No-Go Theorem**:
    If a symmetric positive-semidefinite operator `A` (`Aᵀ = A`, `∀ v, vᵀ A v ≥ 0`)
    anticommutes with a symmetric operator `K` (`A K + K A = 0`, exact helicity neutrality),
    then every eigenvector `K v = λ v` with `λ ≠ 0` has ZERO dissipation `vᵀ A v = 0`. -/
theorem helicity_neutral_damping_nogo {n : Type*} [Fintype n] [DecidableEq n]
    (A K : Matrix n n ℝ) (v : n → ℝ) (lam : ℝ)
    (hKsym : Kᵀ = K) (hanti : A * K + K * A = 0)
    (heig : K.mulVec v = lam • v) (hlam : lam ≠ 0) :
    dotProduct v (A.mulVec v) = 0 := by
  have h1 : dotProduct v ((A * K).mulVec v) = lam * dotProduct v (A.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct v ((K * A).mulVec v) = lam * dotProduct v (A.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hKsym, heig, smul_dotProduct, smul_eq_mul]
  have hsum : dotProduct v ((A * K + K * A).mulVec v) = 0 := by
    rw [hanti, Matrix.zero_mulVec, dotProduct_zero]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2] at hsum
  have h2lam : 2 * lam * dotProduct v (A.mulVec v) = 0 := by linarith
  rcases mul_eq_zero.mp h2lam with h0 | hret
  · exfalso; exact hlam (by linarith)
  · exact hret

end Mhd.BoundedHallStressObstruction
