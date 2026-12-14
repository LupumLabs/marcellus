import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The paired-Poisson block for a matrix recurrence. All identities are algebraic over a
commutative ring and hence apply to exact rational data. -/

namespace Navier.ObservationCertificates.ResidualRecurrence

open Matrix
open scoped BigOperators

abbrev Coord (ι : Type*) := Unit ⊕ (ι ⊕ Unit)

def pack {ι F : Type*} (a : F) (u : ι → F) (b : F) : Coord ι → F
  | .inl _ => a
  | .inr (.inl i) => u i
  | .inr (.inr _) => b

theorem pack_dot {ι F : Type*} [Fintype ι] [CommRing F]
    (a b c d : F) (u v : ι → F) :
    pack a u b ⬝ᵥ pack c v d = a*c + u ⬝ᵥ v + b*d := by
  simp [dotProduct, Fintype.sum_sum_type, pack, add_assoc]

/-- Input data for the matrix recurrence `xᵀ Mⁿ y`, and the scale chosen for the embedding. -/
structure Block (ι F : Type*) where
  M : Matrix ι ι F
  x : ι → F
  y : ι → F
  ε : F

namespace Block

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (B : Block ι F)

def Z := B.ε • B.M
def N := (1 : Matrix ι ι F) - B.Z
def beta := B.x ᵥ* B.N
def p := -(B.beta ᵥ* B.N)
def alpha := B.ε * (B.x ⬝ᵥ (B.y + B.N *ᵥ B.y))

def T : Matrix (Coord ι) (Coord ι) F
  | .inl _, .inr (.inl j) => B.ε * B.p j
  | .inl _, .inr (.inr _) => B.ε * B.alpha
  | .inr (.inl i), .inr (.inl j) => B.Z i j
  | .inr (.inl i), .inr (.inr _) => B.ε * B.y i
  | _, _ => 0

def readout : Coord ι → F := pack 1 0 1

def primal (g : ι → F) : Coord ι → F :=
  pack (1 + B.ε * (B.p ⬝ᵥ g + B.alpha)) g 1

def dual : Coord ι → F :=
  pack 1 ((-B.ε) • B.beta) (1 + B.ε * B.alpha - B.ε ^ 2 * (B.beta ⬝ᵥ B.y))

def shifted (g : ι → F) : Coord ι → F :=
  pack (B.ε * (B.p ⬝ᵥ g + B.alpha)) g 0

/-- The finite middle equation needed for the forward potential. -/
def Solves (g : ι → F) : Prop := B.N *ᵥ g = B.ε • B.y

theorem solves_iff (g : ι → F) : B.Solves g ↔ g = B.ε • B.y + B.Z *ᵥ g := by
  rw [Solves, N, sub_mulVec, one_mulVec, sub_eq_iff_eq_add]

theorem mul_pack (a b : F) (u : ι → F) :
    B.T *ᵥ pack a u b =
      pack (B.ε * (B.p ⬝ᵥ u + B.alpha * b)) (B.Z *ᵥ u + (B.ε * b) • B.y) 0 := by
  funext i
  rcases i with i | i | i <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, T, pack, Finset.mul_sum, mul_add,
      mul_assoc, mul_left_comm, mul_comm]

theorem transpose_mul_pack (a b : F) (u : ι → F) :
    B.Tᵀ *ᵥ pack a u b =
      pack 0 ((B.ε * a) • B.p + u ᵥ* B.Z) (B.ε * (B.alpha * a + B.y ⬝ᵥ u)) := by
  funext i
  rcases i with i | i | i <;>
    simp [mulVec, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply, T, pack,
      Finset.mul_sum, mul_add, mul_assoc, mul_left_comm, mul_comm]

theorem action_primal {g : ι → F} (solved : B.Solves g) : B.T *ᵥ B.primal g = B.shifted g := by
  rw [primal, mul_pack, shifted]
  simp only [mul_one, add_comm (B.Z *ᵥ g), ← (B.solves_iff g).mp solved]

theorem primal_poisson {g : ι → F} (solved : B.Solves g) :
    readout (ι := ι) (F := F) = B.primal g - B.T *ᵥ B.primal g := by
  rw [B.action_primal solved]
  funext i
  rcases i with i | i | i <;> simp [readout, primal, shifted, pack]

theorem dual_poisson :
    readout (ι := ι) (F := F) = B.dual - B.Tᵀ *ᵥ B.dual := by
  rw [dual, transpose_mul_pack]
  have middle : B.p = -(B.beta - B.beta ᵥ* B.Z) := by rw [p, N, vecMul_sub, vecMul_one]
  funext i
  rcases i with i | i | i
  · simp [readout, pack]
  · simp only [readout, Pi.sub_apply, pack, Pi.zero_apply, mul_one, middle, smul_vecMul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [readout, Pi.sub_apply, pack, mul_one, dotProduct_smul, smul_eq_mul,
      dotProduct_comm B.y B.beta]
    ring

/-- The actual unshifted threshold is exactly zero for this same pair of witnesses. -/
theorem threshold_zero {g : ι → F} (solved : B.Solves g) : B.dual ⬝ᵥ B.shifted g = 0 := by
  have equation : B.N *ᵥ g = B.ε • B.y := solved
  rw [dual, shifted, pack_dot]
  simp only [one_mul, mul_zero, add_zero, smul_dotProduct, smul_eq_mul, p, neg_dotProduct,
    ← dotProduct_mulVec, beta, equation, dotProduct_smul, alpha, dotProduct_add]
  ring

private theorem N_Z (u : ι → F) : B.N *ᵥ (B.Z *ᵥ u) = B.Z *ᵥ (B.N *ᵥ u) := by
  simp only [N, sub_mulVec, one_mulVec, mulVec_sub]

private theorem N_iterate {g : ι → F} (solved : B.Solves g) (n : ℕ) :
    B.N *ᵥ (B.Z.mulVec^[n]) g = B.ε ^ (n+1) • (B.M.mulVec^[n]) B.y := by
  induction n with
  | zero => simpa [Solves] using solved
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', B.N_Z, ih, mulVec_smul,
      Z, smul_mulVec, smul_smul, pow_succ B.ε (n+1)]

private theorem iterate_shifted (g : ι → F) (n : ℕ) :
    ∃ a, (B.T.mulVec^[n]) (B.shifted g) = pack a ((B.Z.mulVec^[n]) g) 0 := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ha, B.mul_pack]
    exact ⟨B.ε * (B.p ⬝ᵥ (B.Z.mulVec^[n]) g), by simp⟩

/-- The shifted endpoint at horizon `n+1` encodes the original term at index `n`.
The positive real scale used by the Markov lift will preserve that term's sign. -/
theorem endpoint_succ {g : ι → F} (solved : B.Solves g) (n : ℕ) :
    B.dual ⬝ᵥ (B.T.mulVec^[n+1]) (B.shifted g) =
      -(B.ε ^ (n+2)) * (B.x ⬝ᵥ (B.M.mulVec^[n]) B.y) := by
  let u := (B.Z.mulVec^[n]) g
  obtain ⟨a, ha⟩ := B.iterate_shifted g n
  rw [Function.iterate_succ_apply', ha, B.mul_pack, dual, pack_dot]
  change 1 * (B.ε * (B.p ⬝ᵥ u + B.alpha * 0)) +
    ((-B.ε) • B.beta) ⬝ᵥ (B.Z *ᵥ u + (B.ε * 0) • B.y) + _ * 0 = _
  simp only [one_mul, mul_zero, add_zero, zero_smul, smul_dotProduct, smul_eq_mul]
  have cancel : B.p ⬝ᵥ u - B.beta ⬝ᵥ (B.Z *ᵥ u) = -(B.beta ⬝ᵥ u) := by
    rw [p, neg_dotProduct, ← dotProduct_mulVec, N, sub_mulVec, one_mulVec, dotProduct_sub]
    ring
  calc
    _ = B.ε * (B.p ⬝ᵥ u - B.beta ⬝ᵥ (B.Z *ᵥ u)) := by ring
    _ = _ := by
      rw [cancel, beta, ← dotProduct_mulVec, B.N_iterate solved n, dotProduct_smul, smul_eq_mul,
        pow_succ B.ε (n+1)]
      ring

end Block

end Navier.ObservationCertificates.ResidualRecurrence

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.primal_poisson'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.primal_poisson

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.dual_poisson'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.dual_poisson

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.threshold_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.threshold_zero

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.Block.endpoint_succ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.Block.endpoint_succ
