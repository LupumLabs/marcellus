import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite mixed-action certificates with signed centers and entrywise radii. -/

namespace Max.MixedPairing

open Matrix
open scoped BigOperators

set_option autoImplicit false

section Forms

variable {K I X N J : Type*}
variable [Field K] [Fintype I] [Fintype X] [Fintype N]

/-- The signed pairing of current and field coordinates through a mixed matrix. -/
def mixed (matrix : Matrix I X K) (current : I → K) (field : X → K) : K :=
  current ⬝ᵥ (matrix *ᵥ field)

/-- The same quadratic form as the rational period-lift energy, over any coefficient field. -/
abbrev energy (matrix : Matrix N N K) (v : N → K) : K :=
  mixed matrix v v

theorem mixed_transpose (matrix : Matrix I X K) (current : I → K) (field : X → K) :
    mixed matrix current field = (matrixᵀ *ᵥ current) ⬝ᵥ field := by
  rw [mixed, dotProduct_mulVec, mulVec_transpose]

theorem mixed_sub (a b : Matrix I X K) (i : I → K) (e : X → K) :
    mixed (a - b) i e = mixed a i e - mixed b i e := by
  simp only [mixed, sub_mulVec, dotProduct_sub]

theorem mixed_sum [Fintype J] (a : J → Matrix I X K) (i : I → K) (e : X → K) :
    mixed (∑ j, a j) i e = ∑ j, mixed (a j) i e := by
  simp only [mixed, sum_mulVec, dotProduct_sum]

/-- Expansion in a symmetric metric, with the signed cross term. -/
theorem energy_add_of_isSymm (matrix : Matrix N N K) (symmetric : matrix.IsSymm)
    (u v : N → K) :
    energy matrix (u + v) = energy matrix u + 2 * mixed matrix u v + energy matrix v := by
  have swap : mixed matrix v u = mixed matrix u v := by
    rw [mixed_transpose matrix v u, symmetric.eq, dotProduct_comm]
    rfl
  change (u + v) ⬝ᵥ (matrix *ᵥ (u + v)) = _
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  change energy matrix u + mixed matrix u v + (mixed matrix v u + energy matrix v) = _
  rw [swap]
  ring

/-- Pull a quadratic form back through an explicit coordinate map. -/
theorem energy_pullback {L : Type*} [Fintype L]
    (matrix : Matrix N N K) (embed : Matrix N L K) (v : L → K) :
    energy (embedᵀ * matrix * embed) v = energy matrix (embed *ᵥ v) := by
  simp only [energy, mixed]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem energy_add (a b : Matrix N N K) (v : N → K) :
    energy (a + b) v = energy a v + energy b v := by
  simp only [mixed, add_mulVec, dotProduct_add]

private theorem energy_sub (a b : Matrix N N K) (v : N → K) :
    energy (a - b) v = energy a v - energy b v :=
  mixed_sub a b v v

private theorem energy_smul (s : K) (a : Matrix N N K) (v : N → K) :
    energy (s • a) v = s * energy a v := by
  simp only [mixed, smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem mixed_smul_left (s : K) (a : Matrix I X K) (i : I → K) (e : X → K) :
    mixed a (s • i) e = s * mixed a i e := by
  simp only [mixed, smul_dotProduct, smul_eq_mul]

private theorem energy_smul_vector (s : K) (a : Matrix N N K) (v : N → K) :
    energy a (s • v) = energy a v * (s * s) := by
  simp only [mixed, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem energy_diagonal [DecidableEq N] (d : N → K) (v : N → K) :
    energy (diagonal d) v = ∑ n, d n * (v n)^2 := by
  change (∑ n, v n * (diagonal d *ᵥ v) n) = _
  apply Finset.sum_congr rfl
  intro n _
  rw [mulVec_diagonal]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegativity of the quadratic form, which permits exact local nullspaces. -/
def QuadraticNonnegative (a : Matrix N N K) : Prop :=
  ∀ v, 0 ≤ energy a v

/-- A lower physical metric certificate specifies its direction as a form inequality. -/
def EnergyLe (lower upper : Matrix N N K) : Prop :=
  ∀ v, energy lower v ≤ energy upper v

/-- The same quadratic checker can verify the slack in a metric comparison. -/
theorem energyLe_iff_slack (lower upper : Matrix N N K) :
    EnergyLe lower upper ↔ QuadraticNonnegative (upper - lower) := by
  constructor
  · intro ordered v
    rw [energy_sub]
    exact sub_nonneg.mpr (ordered v)
  · intro checked v
    have nonnegative := checked v
    rw [energy_sub] at nonnegative
    exact sub_nonneg.mp nonnegative

omit [IsStrictOrderedRing K] in
/-- One bijection relabels both dimensions of a checked quadratic form. -/
theorem reindex_nonnegative {L : Type*} [Fintype L]
    (a : Matrix N N K) (labels : L ≃ N) (checked : QuadraticNonnegative a) :
    QuadraticNonnegative (a.submatrix labels labels) := by
  intro v
  change 0 ≤ v ⬝ᵥ (a.submatrix labels labels *ᵥ v)
  rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
  exact checked (v ∘ labels.symm)

/-- Exactly checked Gram weights and factors suffice without an inverse or pivot test. -/
theorem weightedGram_nonnegative {rows : Type*} [Fintype rows] [DecidableEq rows]
    (a : Matrix N N K) (factor : Matrix rows N K) (weights : rows → K)
    (nonnegative : ∀ r, 0 ≤ weights r)
    (factorization : a = factorᵀ * diagonal weights * factor) : QuadraticNonnegative a := by
  intro v
  have pulled : energy (factorᵀ * diagonal weights * factor) v =
      energy (diagonal weights) (factor *ᵥ v) := by
    simp only [energy, mixed]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [factorization, pulled, energy_diagonal]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (nonnegative r) (sq_nonneg _)

end Forms

section Certificate

variable {I X J K : Type*}
variable [Fintype I] [Fintype X] [Field K]

/-- Local mixed-error data and the two quadratic energy charges for its signed center. -/
structure Piece (I X K : Type*) where
  center : Matrix I X K
  radius : Matrix I X K
  current : Matrix I I K
  field : Matrix X X K

def centerBlock (p : Piece I X K) : Matrix (I ⊕ X) (I ⊕ X) K :=
  fromBlocks p.current p.center p.centerᵀ p.field

noncomputable def currentCharge (p : Piece I X K) : Matrix I I K := by
  classical
  exact p.current + diagonal (fun i => ∑ e, p.radius i e)

noncomputable def fieldCharge (p : Piece I X K) : Matrix X X K := by
  classical
  exact p.field + diagonal (fun e => ∑ i, p.radius i e)

private theorem center_energy (p : Piece I X K) (i : I → K) (e : X → K) :
    energy (centerBlock p) (Sum.elim i e) =
      energy p.current i + 2 * mixed p.center i e + energy p.field e := by
  have reverse : mixed p.centerᵀ e i = mixed p.center i e := by
    rw [mixed_transpose, transpose_transpose, mixed, dotProduct_comm]
  simp only [energy, centerBlock, mixed]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct_add]
  change energy p.current i + mixed p.center i e +
    (mixed p.centerᵀ e i + energy p.field e) = _
  rw [reverse]
  simp only [energy, mixed]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The actual mixed error lies in the certified entrywise enclosure. -/
def Enclosed (p : Piece I X K) (actual : Matrix I X K) : Prop :=
  ∀ i e, |actual i e - p.center i e| ≤ p.radius i e

private theorem radius_energy (error radius : Matrix I X K) (i : I → K) (e : X → K)
    (bounds : ∀ a b, |error a b| ≤ radius a b) :
    letI := Classical.decEq I
    letI := Classical.decEq X
    0 ≤ energy (diagonal fun a => ∑ b, radius a b) i + 2 * mixed error i e +
      energy (diagonal fun b => ∑ a, radius a b) e := by
  classical
  have chargeI : energy (diagonal fun a => ∑ b, radius a b) i =
      ∑ a, ∑ b, radius a b * (i a)^2 := by
    rw [energy_diagonal]
    simp_rw [Finset.sum_mul]
  have chargeX : energy (diagonal fun b => ∑ a, radius a b) e =
      ∑ a, ∑ b, radius a b * (e b)^2 := by
    rw [energy_diagonal]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have cross : 2 * mixed error i e =
      ∑ a, ∑ b, 2 * (i a * (error a b * e b)) := by
    simp only [mixed, dotProduct, mulVec, Finset.mul_sum]
  rw [chargeI, cross, chargeX]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have pos : 0 ≤ (radius a b + error a b) / 2 :=
    div_nonneg (by linarith [(neg_le_abs (error a b)).trans (bounds a b)]) (by norm_num)
  have neg : 0 ≤ (radius a b - error a b) / 2 :=
    div_nonneg (sub_nonneg.mpr ((le_abs_self (error a b)).trans (bounds a b))) (by norm_num)
  calc
    0 ≤ (radius a b + error a b) / 2 * (i a + e b)^2 +
        (radius a b - error a b) / 2 * (i a - e b)^2 :=
      add_nonneg (mul_nonneg pos (sq_nonneg _)) (mul_nonneg neg (sq_nonneg _))
    _ = radius a b * (i a)^2 + 2 * (i a * (error a b * e b)) + radius a b * (e b)^2 := by
      ring

/-- The two radius marginals cover all admitted signs of each interval error. -/
theorem piece_energy (p : Piece I X K) (actual : Matrix I X K) (i : I → K) (e : X → K)
    (center : QuadraticNonnegative (centerBlock p)) (enclosed : Enclosed p actual) :
    0 ≤ energy (currentCharge p) i + 2 * mixed actual i e + energy (fieldCharge p) e := by
  classical
  have centerBound := center (Sum.elim i e)
  change 0 ≤ energy (centerBlock p) (Sum.elim i e) at centerBound
  rw [center_energy] at centerBound
  have radiusBound := radius_energy (actual - p.center) p.radius i e enclosed
  rw [mixed_sub] at radiusBound
  rw [currentCharge, fieldCharge, energy_add, energy_add]
  linarith

/-- A squared bound for every admitted current and field coordinate vector. -/
def UniformBound (matrix : Matrix I X K) (current : Matrix I I K) (field : Matrix X X K)
    (boundSq : K) : Prop :=
  ∀ i e, (mixed matrix i e)^2 ≤ boundSq * energy current i * energy field e

private theorem bound_of_energy (matrix : Matrix I X K) (current : Matrix I I K)
    (field : Matrix X X K) (a b : K)
    (nonnegative : ∀ i e, 0 ≤ a * energy current i + 2 * mixed matrix i e + b * energy field e) :
    UniformBound matrix current field (a * b) := by
  intro i e
  have polynomial (t : K) :
      0 ≤ (a * energy current i) * (t * t) + (2 * mixed matrix i e) * t + b * energy field e := by
    have scaled := nonnegative (t • i) e
    rw [energy_smul_vector, mixed_smul_left] at scaled
    convert scaled using 1
    ring
  have discr := discrim_le_zero polynomial
  unfold discrim at discr
  nlinarith only [discr]

/-- Cauchy–Schwarz for a symmetric nonnegative form, including singular forms. -/
theorem mixed_sq_le_of_nonnegative (matrix : Matrix I I K) (symmetric : matrix.IsSymm)
    (nonnegative : QuadraticNonnegative matrix) (u v : I → K) :
    (mixed matrix u v) ^ 2 ≤ energy matrix u * energy matrix v := by
  have bound := bound_of_energy matrix matrix matrix 1 1 (fun x y => by
    simpa only [energy_add_of_isSymm matrix symmetric, one_mul] using nonnegative (x + y)) u v
  simpa only [one_mul] using bound

/-- A local budget may be singular. If either charged energy vanishes,
the enclosed mixed action on those coordinates vanishes as well. -/
theorem piece_squared (p : Piece I X K) (actual : Matrix I X K)
    (center : QuadraticNonnegative (centerBlock p)) (enclosed : Enclosed p actual) :
    UniformBound actual (currentCharge p) (fieldCharge p) 1 := by
  have nonnegative : ∀ i e,
      0 ≤ 1 * energy (currentCharge p) i + 2 * mixed actual i e + 1 * energy (fieldCharge p) e := by
    intro i e
    simpa only [one_mul] using piece_energy p actual i e center enclosed
  simpa only [one_mul] using bound_of_energy actual (currentCharge p) (fieldCharge p) 1 1 nonnegative

variable [Fintype J]

/-- Independent checks on each signed center and on the two accumulated
energy charges. Overlapping comparison regions must fit these same sums. -/
structure Certificate (pieces : J → Piece I X K) (lowerCurrent : Matrix I I K)
    (lowerField : Matrix X X K) (a b : K) : Prop where
  localCenter : ∀ j, QuadraticNonnegative (centerBlock (pieces j))
  currentBudget : QuadraticNonnegative (a • lowerCurrent - ∑ j, currentCharge (pieces j))
  fieldBudget : QuadraticNonnegative (b • lowerField - ∑ j, fieldCharge (pieces j))
  currentScale_nonnegative : 0 ≤ a
  fieldScale_nonnegative : 0 ≤ b

/-- The signed sum of the actual enclosed mixed errors has a uniform bound.
The two metric comparisons link the checker matrices to the physical energies.
The caller must identify the complete stored-minus-reference error with this
sum, including any omitted, repeated, or unresolved contribution. -/
theorem uniform_squared (pieces : J → Piece I X K) (actual : J → Matrix I X K)
    (lowerCurrent : Matrix I I K) (lowerField : Matrix X X K)
    (physicalCurrent : Matrix I I K) (physicalField : Matrix X X K) (a b : K)
    (certificate : Certificate pieces lowerCurrent lowerField a b)
    (enclosed : ∀ j, Enclosed (pieces j) (actual j))
    (currentPhysical : EnergyLe lowerCurrent physicalCurrent)
    (fieldPhysical : EnergyLe lowerField physicalField) :
    UniformBound (∑ j, actual j) physicalCurrent physicalField (a * b) := by
  apply bound_of_energy
  intro i e
  have combined : 0 ≤ ∑ j, (energy (currentCharge (pieces j)) i +
      2 * mixed (actual j) i e + energy (fieldCharge (pieces j)) e) :=
    Finset.sum_nonneg fun j _ => piece_energy (pieces j) (actual j) i e
      (certificate.localCenter j) (enclosed j)
  simp only [Finset.sum_add_distrib] at combined
  rw [← Finset.mul_sum, ← mixed_sum, ← mixed_sum, ← mixed_sum] at combined
  have currentSlack := certificate.currentBudget i
  change 0 ≤ energy (a • lowerCurrent - ∑ j, currentCharge (pieces j)) i at currentSlack
  rw [energy_sub, energy_smul] at currentSlack
  have fieldSlack := certificate.fieldBudget e
  change 0 ≤ energy (b • lowerField - ∑ j, fieldCharge (pieces j)) e at fieldSlack
  rw [energy_sub, energy_smul] at fieldSlack
  have currentGrowth := mul_le_mul_of_nonneg_left (currentPhysical i) certificate.currentScale_nonnegative
  have fieldGrowth := mul_le_mul_of_nonneg_left (fieldPhysical e) certificate.fieldScale_nonnegative
  linarith only [combined, currentSlack, fieldSlack, currentGrowth, fieldGrowth]

end Certificate

end Max.MixedPairing

/-- info: 'Max.MixedPairing.weightedGram_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MixedPairing.weightedGram_nonnegative

/-- info: 'Max.MixedPairing.piece_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MixedPairing.piece_squared

/-- info: 'Max.MixedPairing.uniform_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MixedPairing.uniform_squared
