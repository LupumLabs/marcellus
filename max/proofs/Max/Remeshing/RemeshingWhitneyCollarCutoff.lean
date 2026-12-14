import Max.Geometry.PlanarWhitneyRemesh
import Max.Remeshing.RemeshingWhitneyCollarRelation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A midpoint cutoff certificate for source-free Whitney collars

The finite incidence map identifies the three midpoint values on each triangle with
global CR degrees of freedom. The complete relation is the image of the solutions
of every mean, interior stiffness and wall equation under both port observations.
The cutoff tests the full interior rows, so its product with a solution may have
arbitrary cell means. The certificate applies to the resulting boundary relation
for any supplied symmetric cell stiffness matrices. In a physical application the
assembled incidence, cell matrices and solution must come from the admitted field.
-/

namespace Max.RemeshingWhitneyCollarCutoff

open Matrix
open RemeshingWhitneyCollarRelation (State work)

set_option autoImplicit false

noncomputable section

/-- The port, interior and wall midpoint sets form a disjoint exhaustive partition. -/
abbrev Midpoint (m n interior walls : ℕ) :=
  (Fin m ⊕ Fin n) ⊕ (Fin interior ⊕ Fin walls)

/-- Each local midpoint uses the same global value wherever it occurs. -/
structure Block (m n : ℕ) where
  cells : ℕ
  interior : ℕ
  walls : ℕ
  incident : Fin cells → Fin 3 → Midpoint m n interior walls
  stiffness : Fin cells → Matrix (Fin 3) (Fin 3) ℝ
  symmetric (t) : (stiffness t).IsSymm

variable {m n : ℕ}

namespace Block

variable (B : Block m n)

abbrev Edge := Midpoint m n B.interior B.walls

abbrev incoming (i : Fin m) : B.Edge := .inl (.inl i)
abbrev outgoing (i : Fin n) : B.Edge := .inl (.inr i)
abbrev internal (i : Fin B.interior) : B.Edge := .inr (.inl i)
abbrev wall (i : Fin B.walls) : B.Edge := .inr (.inr i)

def values (q : B.Edge → ℝ) (t : Fin B.cells) : Fin 3 → ℝ := q ∘ B.incident t

def gather (t : Fin B.cells) : Matrix (Fin 3) B.Edge ℝ :=
  of fun i e => if B.incident t i = e then 1 else 0

theorem gather_mulVec (t : Fin B.cells) (q : B.Edge → ℝ) :
    B.gather t *ᵥ q = B.values q t := by
  ext i
  simp [gather, values, mulVec, dotProduct, ite_mul]

/-- Assembled stiffness with all interior, wall and port rows present. -/
def assembled : Matrix B.Edge B.Edge ℝ :=
  ∑ t, (B.gather t)ᵀ * B.stiffness t * B.gather t

def energy (q : B.Edge → ℝ) : ℝ :=
  ∑ t, B.values q t ⬝ᵥ B.stiffness t *ᵥ B.values q t

private theorem pullback_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (v q : κ → ℝ) :
    v ⬝ᵥ (Gᵀ * A * G) *ᵥ q = (G *ᵥ v) ⬝ᵥ A *ᵥ (G *ᵥ q) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Gᵀ, vecMul_transpose]

/-- Assembly against any global midpoint test, before imposing equations. -/
theorem assembled_pairing (v q : B.Edge → ℝ) :
    v ⬝ᵥ B.assembled *ᵥ q = ∑ t, B.values v t ⬝ᵥ B.stiffness t *ᵥ B.values q t := by
  simp only [assembled, sum_mulVec, dotProduct_sum, pullback_pairing, B.gather_mulVec]

private def means : (B.Edge → ℝ) →ₗ[ℝ] (Fin B.cells → ℝ) :=
  LinearMap.pi fun t => ∑ i, LinearMap.proj (B.incident t i)

/-- Zero cell means, all homogeneous interior stiffness rows, and zero wall values. -/
def solutions : Submodule ℝ (B.Edge → ℝ) :=
  LinearMap.ker B.means ⊓
    (LinearMap.ker ((LinearMap.funLeft ℝ ℝ B.internal).comp B.assembled.mulVecLin) ⊓
      LinearMap.ker (LinearMap.funLeft ℝ ℝ B.wall))

theorem mem_solutions (q : B.Edge → ℝ) :
    q ∈ B.solutions ↔ (∀ t, (∑ i, B.values q t i) = 0) ∧
      (∀ e, (B.assembled *ᵥ q) (B.internal e) = 0) ∧ (∀ e, q (B.wall e) = 0) := by
  simp only [solutions, Submodule.mem_inf, LinearMap.mem_ker, funext_iff,
    LinearMap.comp_apply, LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Function.comp_apply,
    means, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, values, Pi.zero_apply]

/-- Both port traces and propagated conormals, including the incoming sign. -/
def boundary : (B.Edge → ℝ) →ₗ[ℝ] (State (Fin m → ℝ) × State (Fin n → ℝ)) :=
  let inner := LinearMap.funLeft ℝ ℝ B.incoming
  let outer := LinearMap.funLeft ℝ ℝ B.outgoing
  (inner.prod (-(inner.comp B.assembled.mulVecLin))).prod
    (outer.prod (outer.comp B.assembled.mulVecLin))

theorem boundary_apply (q : B.Edge → ℝ) :
    B.boundary q = ((q ∘ B.incoming, -((B.assembled *ᵥ q) ∘ B.incoming)),
      (q ∘ B.outgoing, (B.assembled *ᵥ q) ∘ B.outgoing)) := rfl

/-- The complete, uneliminated boundary relation. -/
def relation : Submodule ℝ (State (Fin m → ℝ) × State (Fin n → ℝ)) :=
  B.solutions.map B.boundary

theorem mem_relation (x : State (Fin m → ℝ)) (y : State (Fin n → ℝ)) :
    (x, y) ∈ B.relation ↔ ∃ q ∈ B.solutions, B.boundary q = (x, y) := Iff.rfl

private theorem port_pairing {v q : B.Edge → ℝ}
    (internalRow : ∀ e, (B.assembled *ᵥ q) (B.internal e) = 0)
    (wallZero : ∀ e, v (B.wall e) = 0) :
    v ⬝ᵥ B.assembled *ᵥ q = (v ∘ B.incoming) ⬝ᵥ ((B.assembled *ᵥ q) ∘ B.incoming) +
      (v ∘ B.outgoing) ⬝ᵥ ((B.assembled *ᵥ q) ∘ B.outgoing) := by
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  simp only [internalRow, wallZero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

end Block

/-- Supply is the negative of propagation work for the ordinary midpoint pairing. -/
def supply {k : ℕ} (x : State (Fin k → ℝ)) : ℝ := -work (dotProductBilin ℝ ℝ) x

theorem energy_green (B : Block m n) {q : B.Edge → ℝ} (hq : q ∈ B.solutions) :
    B.energy q = supply (B.boundary q).1 - supply (B.boundary q).2 := by
  have h := (B.mem_solutions q).mp hq
  unfold Block.energy
  rw [← B.assembled_pairing, B.port_pairing h.2.1 h.2.2]
  change _ = -((q ∘ B.incoming) ⬝ᵥ -((B.assembled *ᵥ q) ∘ B.incoming)) -
    (-((q ∘ B.outgoing) ⬝ᵥ ((B.assembled *ᵥ q) ∘ B.outgoing)))
  simp

theorem energy_nonneg (B : Block m n) (hK : ∀ t, (B.stiffness t).PosSemidef)
    (q : B.Edge → ℝ) : 0 ≤ B.energy q :=
  Finset.sum_nonneg fun t _ => by
    simpa only [star_trivial] using (hK t).dotProduct_mulVec_nonneg (B.values q t)

/-- Positive semidefinite stiffness makes supply decrease across any complete state pair. -/
theorem supply_le_of_stiffness_psd (B : Block m n) (hK : ∀ t, (B.stiffness t).PosSemidef)
    {x : State (Fin m → ℝ)} {y : State (Fin n → ℝ)} (hxy : (x, y) ∈ B.relation) :
    supply y ≤ supply x := by
  obtain ⟨q, hq, hb⟩ := (B.mem_relation x y).mp hxy
  have h := energy_nonneg B hK q
  rw [energy_green B hq, hb] at h
  exact sub_nonneg.mp h

/-- A single global cutoff supplies all three diagonal entries on every incident cell. -/
structure Cutoff (B : Block m n) where
  value : B.Edge → ℝ
  range (e) : value e ∈ Set.Icc 0 1
  incoming (i) : value (B.incoming i) = 0
  outgoing (i) : value (B.outgoing i) = 1

private theorem symmetric_pairing {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm)
    (u v : Fin 3 → ℝ) : v ⬝ᵥ K *ᵥ u = u ⬝ᵥ K *ᵥ v := by
  simpa only [hK.eq] using dotProduct_transpose_mulVec K v u

/-- The test `ηq` uses every internal stiffness equation and has the outgoing work as
its sole boundary term. Only the solution is required to have zero cell means. -/
theorem cutoff_green (B : Block m n) (η : Cutoff B) {q : B.Edge → ℝ} (hq : q ∈ B.solutions) :
    (∑ t, B.values q t ⬝ᵥ B.stiffness t *ᵥ (diagonal (B.values η.value t) *ᵥ B.values q t)) =
      -supply (B.boundary q).2 := by
  let v := η.value * q
  have hv (t) : B.values v t = diagonal (B.values η.value t) *ᵥ B.values q t := by
    ext i
    exact (mulVec_diagonal (B.values η.value t) (B.values q t) i).symm
  have h := (B.mem_solutions q).mp hq
  have hi : v ∘ B.incoming = 0 := funext fun i => by simp [v, η.incoming]
  have ho : v ∘ B.outgoing = q ∘ B.outgoing := funext fun i => by simp [v, η.outgoing]
  have hw (e) : v (B.wall e) = 0 := by simp [v, h.2.2 e]
  calc
    _ = ∑ t, B.values v t ⬝ᵥ B.stiffness t *ᵥ B.values q t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hv, symmetric_pairing (B.symmetric t)]
    _ = v ⬝ᵥ B.assembled *ᵥ q := (B.assembled_pairing v q).symm
    _ = _ := by
      rw [B.port_pairing h.2.1 hw, hi, ho, zero_dotProduct, zero_add]
      change _ = -(-((q ∘ B.outgoing) ⬝ᵥ ((B.assembled *ᵥ q) ∘ B.outgoing)))
      rw [neg_neg]

/-- The two coordinates in the zero-mean plane are the first two midpoints. -/
def plane : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]

theorem mean_zero_iff_plane (u : Fin 3 → ℝ) :
    (∑ i, u i) = 0 ↔ ∃ ξ : Fin 2 → ℝ, plane *ᵥ ξ = u := by
  simp only [Fin.sum_univ_three]
  constructor
  · intro h
    refine ⟨![u 0, u 1], ?_⟩
    ext i
    fin_cases i <;> simp [plane, mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  · rintro ⟨ξ, rfl⟩
    simp [plane, mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Pullback of the symmetrized cutoff form plus `α` times the cell energy. -/
def restricted (K : Matrix (Fin 3) (Fin 3) ℝ) (η : Fin 3 → ℝ) (α : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  planeᵀ * ((2 : ℝ)⁻¹ • (K * diagonal η + diagonal η * K) + α • K) * plane

theorem restricted_symmetric {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm)
    (η : Fin 3 → ℝ) (α : ℝ) : (restricted K η α).IsSymm := by
  show (restricted K η α)ᵀ = _
  simp only [restricted, transpose_mul, transpose_add, transpose_smul, transpose_transpose,
    diagonal_transpose, hK.eq, Matrix.mul_assoc, add_comm (diagonal η * K) (K * diagonal η)]

theorem restricted_evaluation {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm)
    (η : Fin 3 → ℝ) (α : ℝ) (ξ : Fin 2 → ℝ) :
    ξ ⬝ᵥ restricted K η α *ᵥ ξ =
      (plane *ᵥ ξ) ⬝ᵥ K *ᵥ (diagonal η *ᵥ (plane *ᵥ ξ)) +
        α * ((plane *ᵥ ξ) ⬝ᵥ K *ᵥ (plane *ᵥ ξ)) := by
  let u := plane *ᵥ ξ
  have cross : u ⬝ᵥ (diagonal η * K) *ᵥ u = u ⬝ᵥ (K * diagonal η) *ᵥ u := by
    simpa only [transpose_mul, diagonal_transpose, hK.eq] using
      dotProduct_transpose_mulVec (K * diagonal η) u u
  unfold restricted
  rw [Block.pullback_pairing]
  change u ⬝ᵥ ((2 : ℝ)⁻¹ • (K * diagonal η + diagonal η * K) + α • K) *ᵥ u =
    u ⬝ᵥ K *ᵥ (diagonal η *ᵥ u) + α * (u ⬝ᵥ K *ᵥ u)
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, cross]
  rw [← mulVec_mulVec u K (diagonal η)]
  ring

/-- Every zero-mean midpoint vector inherits the verified two-dimensional inequality. -/
theorem cell_cutoff_nonneg {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm)
    {η u : Fin 3 → ℝ} {α : ℝ} (cert : (restricted K η α).PosSemidef)
    (mean : (∑ i, u i) = 0) :
    0 ≤ u ⬝ᵥ K *ᵥ (diagonal η *ᵥ u) + α * (u ⬝ᵥ K *ᵥ u) := by
  obtain ⟨ξ, rfl⟩ := (mean_zero_iff_plane u).mp mean
  simpa only [star_trivial, restricted_evaluation hK] using cert.dotProduct_mulVec_nonneg ξ

/-- The two diagonals and the determinant are an exact replay of the matrix PSD test,
including a zero diagonal. -/
theorem restricted_psd_iff {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm)
    (η : Fin 3 → ℝ) (α : ℝ) :
    let A := restricted K η α
    A.PosSemidef ↔ 0 ≤ A 0 0 ∧ 0 ≤ A 1 1 ∧ (A 0 1) ^ 2 ≤ A 0 0 * A 1 1 := by
  let A := restricted K η α
  change A.PosSemidef ↔ _
  have symm : A.IsSymm := restricted_symmetric hK η α
  have entry : A 1 0 = A 0 1 := congrFun (congrFun symm.eq 0) 1
  have eval (x : Fin 2 → ℝ) : x ⬝ᵥ A *ᵥ x =
      A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, entry]
    ring
  rw [PlanarWhitneyRemesh.principal_minors_iff, posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h x y
    simpa only [star_trivial, eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h.2 ![x, y]
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using symm.eq
    · simpa only [star_trivial, eval] using h (x 0) (x 1)

/-- A common cutoff and a PSD check for each triangle at the actual block ratio. -/
structure Certificate (B : Block m n) (s : ℝ) extends Cutoff B where
  psd (t) : (restricted (B.stiffness t) (B.values value t) (s ^ 4 - 1)⁻¹).PosSemidef

/-- The outgoing supply is bounded by the certified coefficient times the exact block energy. -/
theorem cutoff_supply_le (B : Block m n) (η : Cutoff B) {α : ℝ}
    (psd : ∀ t, (restricted (B.stiffness t) (B.values η.value t) α).PosSemidef)
    {x : State (Fin m → ℝ)} {y : State (Fin n → ℝ)} (hxy : (x, y) ∈ B.relation) :
    supply y ≤ α * (supply x - supply y) := by
  obtain ⟨q, hq, hb⟩ := (B.mem_relation x y).mp hxy
  have means := ((B.mem_solutions q).mp hq).1
  have sum := Finset.sum_nonneg (s := Finset.univ) fun t _ =>
    cell_cutoff_nonneg (B.symmetric t) (psd t) (means t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Block.energy, cutoff_green B η hq,
    energy_green B hq, hb] at sum
  change 0 ≤ -supply y + α * (supply x - supply y) at sum
  linarith only [sum]

/-- The multiplied inequality composes directly along a chain of variable ratios. -/
theorem quartic_transfer_mul (B : Block m n) {s : ℝ} (hs : 1 < s) (cert : Certificate B s)
    {x : State (Fin m → ℝ)} {y : State (Fin n → ℝ)} (hxy : (x, y) ∈ B.relation) :
    s ^ 4 * supply y ≤ supply x := by
  have h := cutoff_supply_le B cert.toCutoff cert.psd hxy
  have denom : 0 < s ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hs (by decide))
  have bound : supply y ≤ (supply x - supply y) / (s ^ 4 - 1) := by
    simpa only [div_eq_inv_mul] using h
  linarith only [(le_div_iff₀ denom).mp bound]

/-- A local PSD certificate controls every state of the complete relation, including
branches that share an incoming trace. Passivity of a continuation can be imposed separately. -/
theorem quartic_transfer (B : Block m n) {s : ℝ} (hs : 1 < s) (cert : Certificate B s)
    {x : State (Fin m → ℝ)} {y : State (Fin n → ℝ)} (hxy : (x, y) ∈ B.relation) :
    supply y ≤ (s ^ 4)⁻¹ * supply x := by
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans hs) 4)).mpr
  simpa only [mul_comm] using quartic_transfer_mul B hs cert hxy

namespace Controls

private abbrev E := Midpoint 2 1 1 1

private def incidence : Fin 2 → Fin 3 → E :=
  ![![.inl (.inr 0), .inl (.inl 0), .inr (.inl 0)],
    ![.inr (.inl 0), .inl (.inl 1), .inr (.inr 0)]]

private def stiffness : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![6, -5, -1; -5, 6, -1; -1, -1, 2], !![1, 4, -5; 4, 17, -21; -5, -21, 26]]

/-- A two-triangle algebraic control with two incoming midpoints and one outgoing midpoint. -/
abbrev twoCell : Block 2 1 where
  cells := 2
  interior := 1
  walls := 1
  incident := incidence
  stiffness := stiffness
  symmetric t := by
    ext i j
    fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

private def potential : twoCell.Edge → ℝ :=
  Sum.elim (Sum.elim ![2, 3] (fun _ => 1)) (Sum.elim (fun _ => -3) (fun _ => 0))

private def rows : E → ℝ :=
  Sum.elim (Sum.elim ![10, 39] (fun _ => -1)) (Sum.elim (fun _ => 0) (fun _ => -48))

private theorem assembled_rows : twoCell.assembled *ᵥ potential = rows := by
  rw [Block.assembled, sum_mulVec]
  simp only [← mulVec_mulVec, Block.gather_mulVec]
  ext e
  rcases e with (i | i) | (i | i) <;> fin_cases i
  all_goals
    norm_num [twoCell, Block.gather, Block.values, incidence, stiffness, rows, potential,
      mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, transpose_apply, Sum.elim]
    simp (config := { decide := true })
    norm_num

private theorem solution : potential ∈ twoCell.solutions := by
  rw [twoCell.mem_solutions]
  refine ⟨?_, ?_, fun _ => rfl⟩
  · intro t
    fin_cases t <;> norm_num [Block.values, twoCell, incidence, potential, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro e
    rw [assembled_rows]
    rfl

private def cutoff : Cutoff twoCell where
  value := Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1))
    (Sum.elim (fun _ => 1 / 20) (fun _ => 0))
  range := by rintro ((i | o) | (h | w)) <;> norm_num
  incoming _ := rfl
  outgoing _ := rfl

/-- The shared interior cutoff is `1/20`. Each projected matrix passes the principal-minor test. -/
def twoCellCertificate : Certificate twoCell 2 where
  toCutoff := cutoff
  psd t := by
    apply (restricted_psd_iff (twoCell.symmetric t) _ _).mpr
    fin_cases t <;> norm_num [restricted, plane, Block.values, twoCell, incidence, stiffness,
      cutoff, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct, Matrix.cons_val, transpose_apply]

/-- The internal residual cancels and the grounded wall has a reaction. On the first
triangle the cutoff test has midpoint sum `17/20`, while the solution has zero mean. -/
theorem two_cell_regression :
    ∃ q ∈ twoCell.solutions, (twoCell.assembled *ᵥ q) (twoCell.wall 0) = -48 ∧
      (∑ i, twoCell.values (twoCellCertificate.value * q) 0 i) = 17 / 20 ∧
      supply (twoCell.boundary q).1 = 137 ∧ supply (twoCell.boundary q).2 = 1 ∧
      2 ^ 4 * supply (twoCell.boundary q).2 ≤ supply (twoCell.boundary q).1 := by
  refine ⟨potential, solution, ?_, ?_, ?_, ?_, ?_⟩
  · rw [assembled_rows]
    rfl
  · norm_num [twoCellCertificate, cutoff, Block.values, twoCell, incidence, potential,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · rw [twoCell.boundary_apply, assembled_rows]
    norm_num [supply, RemeshingWhitneyCollarRelation.work, dotProduct, Fin.sum_univ_two,
      Block.incoming, potential, rows]
  · rw [twoCell.boundary_apply, assembled_rows]
    norm_num [supply, RemeshingWhitneyCollarRelation.work, dotProduct, Block.outgoing, potential, rows]
  · exact quartic_transfer_mul twoCell (by norm_num) twoCellCertificate
      ((twoCell.mem_relation _ _).mpr ⟨potential, solution, rfl⟩)


end Controls

end

end Max.RemeshingWhitneyCollarCutoff

/-- info: 'Max.RemeshingWhitneyCollarCutoff.energy_green' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarCutoff.energy_green

/-- info: 'Max.RemeshingWhitneyCollarCutoff.cutoff_green' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarCutoff.cutoff_green

/-- info: 'Max.RemeshingWhitneyCollarCutoff.restricted_psd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarCutoff.restricted_psd_iff

/-- info: 'Max.RemeshingWhitneyCollarCutoff.quartic_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarCutoff.quartic_transfer

/-- info: 'Max.RemeshingWhitneyCollarCutoff.Controls.two_cell_regression' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarCutoff.Controls.two_cell_regression
