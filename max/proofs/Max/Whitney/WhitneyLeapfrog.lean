import Max.Whitney.CoarseSplitCertificate
import Max.BackwardEuler.StaggeredLeapfrog
import Max.Whitney.WhitneyPatchPhysicalCurl
import Max.Whitney.WhitneyPatchTwoCellMesh

/-! # Whitney instance of the staggered leapfrog layer

The squared-curl patch Gram of the Whitney modules is the staggered stiffness of a cellwise curl
and a cellwise mass.

* `patchCurlForm_eq_stiffness`: `WhitneyTetrahedralMoments.patchCurlForm` equals
  `StaggeredLeapfrog.stiffness (cellMass ...) (cellCurl ...)`. `cellCurl` lists the Cartesian curl
  components of every cell, and `cellMass` weights component `k` of an owned cell `c` by
  `volumeQ (cells c) / h`, the weight with which `patchCurlForm` sums them. The face space of the
  staggered scheme is here `C → Fin 3 → ℝ`, one constant vector per cell; Whitney curls are
  constant on each cell (`WhitneyTetrahedralMoments.curl_whitney`).
* `localCurl_eq_stiffness`: the same for the zero-extended chart Gram `localCurl`.

`Reference` defines the lowest-order Whitney edge mass on all six directed edges of the
reference tetrahedron with vertices `0, x, y, z`, the upper cell of `WhitneyPatchTwoCellMesh`,
from the exact moments `pieceWorkQ`. `Reference.massMatrix_eq_integral`
and `Reference.stiffnessMatrix_eq_integral` identify its entries and those of the curl stiffness
with the Whitney `L²` Gram and curl Gram on the cell. Over `ℚ`:

* `Reference.slack`: with `τ = 1/5` and margin `ε = 1`,
  `ε Mε x x ≤ 4 Mε x x - τ τ K x x` for every `x`. The certificate is an exact factorization
  `3 Mε - K / 25 = Fᵀ diag(w) F` with nonnegative `w`, both checked by `decide +kernel` and read
  through `MixedPairing.weightedGram_nonnegative`;
* `Reference.exists_staggered`: every initial edge field and curl field starts a load-free
  staggered trajectory at step `1/5`, built with the exact inverse of the edge mass;
* `Reference.bounded`: every load-free staggered trajectory at step `1/5` has
  `Mε (e n) (e n) ≤ 4 E₀` at every step, by `StaggeredLeapfrog.electric_bound`;
* `Reference.unbounded_at_quarter`: at step `1/4` an eigenvector with eigenvalue `64` gives a
  load-free trajectory whose edge mass at step `n` is at least `n^2 / 3`.
-/

namespace Max.WhitneyLeapfrog

set_option autoImplicit false

open LinearMap (BilinForm)
open AffineTetrahedralOverlap WhitneyTetrahedralMoments
open StaggeredLeapfrog (stiffness stiffness_apply Staggered)

noncomputable section

section Patch

variable {C E : Type*} [Fintype E] (cells : C → Tet) (incident : C → E → Option (Fin 4 × Fin 4))

/-- The Cartesian curl components of every cell, as one linear map of edge circulations. -/
def cellCurl : (E → ℝ) →ₗ[ℝ] (C → Fin 3 → ℝ) :=
  LinearMap.pi fun c => LinearMap.pi fun k => curlRow cells incident c k

/-- A weighted sum of squares on cellwise constant vector fields. Component `k` of an owned cell
`c` has weight `volumeQ (cells c) / h`; cells outside `owned` have weight zero. -/
def cellMass (owned : Finset C) (h : ℝ) : BilinForm ℝ (C → Fin 3 → ℝ) :=
  ∑ c ∈ owned, ((volumeQ (cells c) : ℝ) / h) • ∑ k : Fin 3,
    (LinearMap.mul ℝ ℝ).compl₁₂
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : C => Fin 3 → ℝ) c))
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : C => Fin 3 → ℝ) c))

theorem cellMass_apply (owned : Finset C) (h : ℝ) (u w : C → Fin 3 → ℝ) :
    cellMass cells owned h u w =
      ∑ c ∈ owned, ((volumeQ (cells c) : ℝ) / h) * ∑ k, u c k * w c k := by
  simp [cellMass, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply]

/-- At a positive tick length the cellwise mass is positive semidefinite. -/
theorem cellMass_isPosSemidef (owned : Finset C) {h : ℝ} (hh : 0 < h) :
    (cellMass cells owned h).IsPosSemidef := by
  refine ⟨⟨fun u w => ?_⟩, ⟨fun u => ?_⟩⟩
  · simp only [cellMass_apply, mul_comm (u _ _)]
  · rw [cellMass_apply]
    refine Finset.sum_nonneg fun c _ => mul_nonneg ?_ (Finset.sum_nonneg fun k _ =>
      mul_self_nonneg _)
    exact div_nonneg (Rat.cast_nonneg.mpr (volumeQ_pos _).le) hh.le

/-- The physical patch curl Gram is the staggered stiffness of the cell curls and the cellwise
mass. -/
theorem patchCurlForm_eq_stiffness (owned : Finset C) (h : ℝ) :
    patchCurlForm cells incident owned h =
      stiffness (cellMass cells owned h) (cellCurl cells incident) := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [patchCurlForm_apply, stiffness_apply, cellMass_apply]
  rfl

/-- The zero-extended chart Gram of `WhitneyPatchPhysicalCurl` is the staggered stiffness of the
cell curls of the extended field and the cellwise mass. -/
theorem localCurl_eq_stiffness (frame : WhitneyPatchFrame.Frame cells E) (owned : Finset C)
    (h : ℝ) :
    WhitneyPatchPhysicalCurl.localCurl frame owned h =
      stiffness (cellMass cells owned h)
        (cellCurl cells frame.incident ∘ₗ WhitneyPatchFrame.extend (frame.active owned)) := by
  rw [WhitneyPatchPhysicalCurl.localCurl, patchCurlForm_eq_stiffness]
  rfl

end Patch

end

/-! ## The reference tetrahedron -/

namespace Reference

open Matrix
open MixedPairing (energy)

/-- The reference tetrahedron with vertices `0, x, y, z`, the upper cell of the two-cell mesh. -/
abbrev cell : Tet := WhitneyPatchTwoCellMesh.cells false

/-- The six directed edges of the cell, from lower to higher local vertex. -/
def edge : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The lowest-order Whitney edge mass of the cell, from the exact rational moments. -/
def massMatrix : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  pieceWorkQ cell cell cell (edge i).1 (edge i).2 (edge j).1 (edge j).2

/-- Column `i` is the constant Cartesian curl of the Whitney field of edge `i`. -/
def curlMatrix : Matrix (Fin 3) (Fin 6) ℚ := fun k i => curlQ cell (edge i).1 (edge i).2 k

/-- The squared-curl stiffness of the cell. -/
def stiffnessMatrix : Matrix (Fin 6) (Fin 6) ℚ :=
  curlMatrixᵀ * (volumeQ cell • (1 : Matrix (Fin 3) (Fin 3) ℚ)) * curlMatrix

/-- Edge mass form. -/
def edgeMass : BilinForm ℚ (Fin 6 → ℚ) := Matrix.toBilin' massMatrix

/-- Mass of constant vector fields on the cell, the face mass of this staggered scheme. -/
def curlMass : BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' (volumeQ cell • (1 : Matrix (Fin 3) (Fin 3) ℚ))

/-- The curl from edge circulations to constant vector fields. -/
def curlMap : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) := Matrix.toLin' curlMatrix

theorem stiffness_eq : stiffness curlMass curlMap = Matrix.toBilin' stiffnessMatrix :=
  (Matrix.toBilin'_comp _ _ _ : curlMass.comp curlMap curlMap = _)

theorem massMatrix_eq : massMatrix = !![1/12, 1/24, 1/24, 0, 0, 0; 1/24, 1/12, 1/24, 0, 0, 0;
    1/24, 1/24, 1/12, 0, 0, 0; 0, 0, 0, 1/30, 1/120, -1/120; 0, 0, 0, 1/120, 1/30, 1/120;
    0, 0, 0, -1/120, 1/120, 1/30] := by
  decide +kernel

theorem curlMatrix_eq :
    curlMatrix = !![0, 2, -2, 0, 0, 2; -2, 0, 2, 0, -2, 0; 2, -2, 0, 2, 0, 0] := by
  decide +kernel

theorem volume_eq : volumeQ cell = 1 / 6 := by decide +kernel

/-- Each stiffness entry is the repository's exact curl metric `pieceCurlQ` on the cell. -/
theorem stiffnessMatrix_entry (i j : Fin 6) :
    stiffnessMatrix i j = pieceCurlQ cell cell cell (edge i).1 (edge i).2 (edge j).1 (edge j).2 :=
  by revert i j; decide +kernel

/-- Each edge mass entry is the `L²` pairing of two Whitney fields on the cell. -/
theorem massMatrix_eq_integral (i j : Fin 6) :
    (massMatrix i j : ℝ) = ∫ x in carrier cell,
      whitney cell (edge i).1 (edge i).2 x ⬝ᵥ whitney cell (edge j).1 (edge j).2 x :=
  (integral_whitney_dot cell cell cell _ _ _ _).symm

/-- Each stiffness entry is the `L²` pairing of two Whitney curls on the cell. -/
theorem stiffnessMatrix_eq_integral (i j : Fin 6) :
    (stiffnessMatrix i j : ℝ) = ∫ x in carrier cell,
      curl (whitney cell (edge i).1 (edge i).2) x ⬝ᵥ
        curl (whitney cell (edge j).1 (edge j).2) x := by
  rw [stiffnessMatrix_entry, integral_curl_dot_eq_rat]

/-- The factor of the slack certificate, unit upper triangular. -/
def factor : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 91/118, 91/118, -8/59, -8/59, 0; 0, 1, 91/209, 16/27, 1456/5643, -1888/5643;
    0, 0, 1, 0, 16/27, 16/27; 0, 0, 0, 1, 149/676, -149/676; 0, 0, 0, 0, 1, 149/527;
    0, 0, 0, 0, 0, 1]

/-- The weights of the slack certificate. -/
def weights : Fin 6 → ℚ := ![59/300, 1881/23600, 27/418, 169/4050, 5797/146016, 77/2108]

/-- The slack `(4 - ε) Mε - τ τ K` at `τ = 1/5`, `ε = 1` factors exactly. -/
theorem slack_factorization :
    (3 : ℚ) • massMatrix - (1 / 25 : ℚ) • stiffnessMatrix =
      factorᵀ * Matrix.diagonal weights * factor := by
  rw [stiffnessMatrix, massMatrix_eq, curlMatrix_eq, volume_eq]
  decide +kernel

/-- Step-size certificate at `τ = 1/5` with margin `ε = 1`. -/
theorem slack (x : Fin 6 → ℚ) :
    1 * edgeMass x x ≤ 4 * edgeMass x x - 1 / 5 * (1 / 5) * stiffness curlMass curlMap x x := by
  have nonneg := MixedPairing.weightedGram_nonnegative _ factor weights (by decide +kernel)
    slack_factorization x
  rw [CoarseSplit.energy_sub_matrix, CoarseSplit.energy_smul_matrix,
    CoarseSplit.energy_smul_matrix] at nonneg
  rw [stiffness_eq, edgeMass, Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  change 0 ≤ 3 * energy massMatrix x - 1 / 25 * energy stiffnessMatrix x at nonneg
  change 1 * energy massMatrix x ≤ 4 * energy massMatrix x -
    1 / 5 * (1 / 5) * energy stiffnessMatrix x
  linarith

theorem massMatrix_transpose : massMatrixᵀ = massMatrix := by
  rw [massMatrix_eq]
  decide +kernel

theorem edgeMass_isSymm : edgeMass.IsSymm :=
  ⟨fun x y => by
    rw [edgeMass, Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, massMatrix_transpose, dotProduct_comm]⟩

theorem curlMass_apply (u w : Fin 3 → ℚ) : curlMass u w = volumeQ cell * (u ⬝ᵥ w) := by
  rw [curlMass, Matrix.toBilin'_apply', Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

theorem curlMass_isSymm : curlMass.IsSymm :=
  ⟨fun u w => by rw [curlMass_apply, curlMass_apply, dotProduct_comm]⟩

theorem curlMass_nonneg (u : Fin 3 → ℚ) : 0 ≤ curlMass u u := by
  rw [curlMass_apply]
  exact mul_nonneg (volumeQ_pos _).le (Finset.sum_nonneg fun k _ => mul_self_nonneg (u k))

/-- All-time bound on the cell. Every load-free staggered trajectory at step `1/5` has edge mass
at most four times its initial energy at every step. -/
theorem bounded {e : ℕ → Fin 6 → ℚ} {h : ℕ → Fin 3 → ℚ}
    (s : Staggered edgeMass curlMass curlMap (1 / 5) e h 0) (n : ℕ) :
    edgeMass (e n) (e n) ≤ 4 * StaggeredLeapfrog.energy edgeMass curlMass e h 0 := by
  have := StaggeredLeapfrog.electric_bound edgeMass_isSymm curlMass_isSymm s curlMass_nonneg
    slack n
  linarith

/-- The exact inverse of the edge mass. -/
def massInverse : Matrix (Fin 6) (Fin 6) ℚ :=
  !![18, -6, -6, 0, 0, 0; -6, 18, -6, 0, 0, 0; -6, -6, 18, 0, 0, 0; 0, 0, 0, 36, -12, 12;
    0, 0, 0, -12, 36, -12; 0, 0, 0, 12, -12, 36]

theorem massInverse_mul : massInverseᵀ * massMatrix = 1 := by
  rw [massMatrix_eq]
  decide +kernel

/-- One staggered step at `τ = 1/5`: Faraday's law on the curl field, then Ampere's law solved
on the edge field with the inverse edge mass. -/
def advance (p : (Fin 6 → ℚ) × (Fin 3 → ℚ)) : (Fin 6 → ℚ) × (Fin 3 → ℚ) :=
  (p.1 + (1 / 5 : ℚ) • (massInverse *ᵥ (curlMatrixᵀ *ᵥ
      (volumeQ cell • (p.2 - (1 / 5 : ℚ) • curlMap p.1)))),
    p.2 - (1 / 5 : ℚ) • curlMap p.1)

/-- The orbit of an initial edge field and curl field. -/
def orbit (e₀ : Fin 6 → ℚ) (h₀ : Fin 3 → ℚ) : ℕ → (Fin 6 → ℚ) × (Fin 3 → ℚ)
  | 0 => (e₀, h₀)
  | n + 1 => advance (orbit e₀ h₀ n)

/-- Ampere's law for the solved edge update. -/
theorem ampere_solved (g : Fin 3 → ℚ) (w : Fin 6 → ℚ) :
    edgeMass ((1 / 5 : ℚ) • (massInverse *ᵥ (curlMatrixᵀ *ᵥ (volumeQ cell • g)))) w =
      1 / 5 * curlMass g (curlMap w) := by
  rw [edgeMass, Matrix.toBilin'_apply', smul_dotProduct, ← Matrix.vecMul_transpose massInverse,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, massInverse_mul, Matrix.vecMul_one,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, smul_dotProduct, curlMass_apply,
    curlMap, Matrix.toLin'_apply, smul_eq_mul, smul_eq_mul]

/-- Every initial edge field and curl field starts a load-free staggered trajectory. -/
theorem exists_staggered (e₀ : Fin 6 → ℚ) (h₀ : Fin 3 → ℚ) :
    ∃ (e : ℕ → Fin 6 → ℚ) (h : ℕ → Fin 3 → ℚ), e 0 = e₀ ∧ h 0 = h₀ ∧
      Staggered edgeMass curlMass curlMap (1 / 5) e h 0 := by
  refine ⟨fun n => (orbit e₀ h₀ n).1, fun n => (orbit e₀ h₀ n).2, rfl, rfl,
    fun n => by simp only [orbit, advance], fun n w => ?_⟩
  simp only [orbit, advance, add_sub_cancel_left, ampere_solved, Pi.zero_apply,
    LinearMap.zero_apply, add_zero]

/-- The eigenvalue `64` on the cell: `K v = 64 Mε v` with `Mε v v = 1/3`. -/
theorem eigen (w : Fin 6 → ℚ) :
    stiffness curlMass curlMap ![2, -1, -1, 1, 1, 0] w = 64 * edgeMass ![2, -1, -1, 1, 1, 0] w := by
  have row : ![2, -1, -1, 1, 1, 0] ᵥ* stiffnessMatrix =
      (64 : ℚ) • (![2, -1, -1, 1, 1, 0] ᵥ* massMatrix) := by
    rw [stiffnessMatrix, massMatrix_eq, curlMatrix_eq, volume_eq]
    decide +kernel
  rw [stiffness_eq, edgeMass, Matrix.toBilin'_apply', Matrix.toBilin'_apply',
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, row, smul_dotProduct, smul_eq_mul]

/-- Sharpness on the cell. At step `1/4` there is a load-free staggered trajectory whose edge
mass at step `n` is at least `n^2 / 3`. -/
theorem unbounded_at_quarter :
    ∃ (e : ℕ → Fin 6 → ℚ) (h : ℕ → Fin 3 → ℚ),
      Staggered edgeMass curlMass curlMap (1 / 4) e h 0 ∧
        ∀ n : ℕ, (n : ℚ) ^ 2 * (1 / 3) ≤ edgeMass (e n) (e n) := by
  have mass : edgeMass ![2, -1, -1, 1, 1, 0] ![2, -1, -1, 1, 1, 0] = 1 / 3 := by
    rw [edgeMass, Matrix.toBilin'_apply', massMatrix_eq]
    decide +kernel
  obtain ⟨e, h, s, growth⟩ := StaggeredLeapfrog.unbounded_at_cfl eigen (by rw [mass]; norm_num)
    (by norm_num : (4 : ℚ) ≤ 1 / 4 * (1 / 4) * 64)
  exact ⟨e, h, s, fun n => mass ▸ growth n⟩

end Reference

/--
info: 'Max.WhitneyLeapfrog.patchCurlForm_eq_stiffness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms patchCurlForm_eq_stiffness

/--
info: 'Max.WhitneyLeapfrog.Reference.bounded' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reference.bounded

/--
info: 'Max.WhitneyLeapfrog.Reference.exists_staggered' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reference.exists_staggered

/--
info: 'Max.WhitneyLeapfrog.Reference.unbounded_at_quarter' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reference.unbounded_at_quarter

end Max.WhitneyLeapfrog
