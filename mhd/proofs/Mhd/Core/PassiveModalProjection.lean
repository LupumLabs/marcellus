import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel

/-! Signed active coordinates for a passive magnetic restart in real energy units. -/

namespace Mhd.PassiveModalProjection

open Matrix
open scoped BigOperators Matrix

variable {mag act vel : Type*} [Fintype mag] [Fintype act]

/-- Evidence for a fixed active basis. The orthogonal complement is autonomous
because the original damping is symmetric and the coupling lies in the basis. -/
structure ActiveBasis [DecidableEq act]
    (U : Matrix mag act ℝ) (D : Matrix mag mag ℝ) (Dₐ : Matrix act act ℝ)
    (B : Matrix mag vel ℝ) (C : Matrix act vel ℝ) : Prop where
  orthonormal : Uᵀ * U = 1
  invariant : D * U = U * Dₐ
  symmetric : D.IsSymm
  coupling : B = U * C

noncomputable def coordinates (U : Matrix mag act ℝ) (b : mag → ℝ) : act → ℝ := Uᵀ *ᵥ b

noncomputable def hidden (U : Matrix mag act ℝ) (b : mag → ℝ) : mag → ℝ :=
  b - U *ᵥ coordinates U b

section Basis

variable [DecidableEq act] {U : Matrix mag act ℝ} {D : Matrix mag mag ℝ}
  {Dₐ : Matrix act act ℝ} {B : Matrix mag vel ℝ} {C : Matrix act vel ℝ}

theorem ActiveBasis.compressed_damping (basis : ActiveBasis U D Dₐ B C) :
    Uᵀ * D * U = Dₐ := by
  rw [Matrix.mul_assoc, basis.invariant, ← Matrix.mul_assoc, basis.orthonormal, one_mul]

theorem ActiveBasis.active_damping_nonneg (basis : ActiveBasis U D Dₐ B C)
    (hD : D.PosSemidef) : Dₐ.PosSemidef := by
  rw [← basis.compressed_damping]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same U

theorem ActiveBasis.transpose_invariant (basis : ActiveBasis U D Dₐ B C) :
    Uᵀ * D = Dₐ * Uᵀ := by
  have h := congrArg Matrix.transpose basis.invariant
  simp only [transpose_mul, basis.symmetric.eq] at h
  have symmetric : Dₐᵀ = Dₐ := by
    calc
      Dₐᵀ = Dₐᵀ * (Uᵀ * U) := by rw [basis.orthonormal, mul_one]
      _ = (Dₐᵀ * Uᵀ) * U := by rw [Matrix.mul_assoc]
      _ = Uᵀ * D * U := by rw [← h]
      _ = Dₐ := basis.compressed_damping
  simpa only [symmetric] using h

theorem ActiveBasis.coordinates_lift (basis : ActiveBasis U D Dₐ B C) (y : act → ℝ) :
    coordinates U (U *ᵥ y) = y := by
  rw [coordinates, mulVec_mulVec, basis.orthonormal, one_mulVec]

theorem ActiveBasis.hidden_orthogonal (basis : ActiveBasis U D Dₐ B C) (b : mag → ℝ) :
    coordinates U (hidden U b) = 0 := by
  unfold hidden
  change Uᵀ *ᵥ (b - U *ᵥ coordinates U b) = 0
  rw [mulVec_sub]
  change coordinates U b - coordinates U (U *ᵥ coordinates U b) = 0
  rw [basis.coordinates_lift, sub_self]

/-- Signed return is independent of the hidden field for every physical start. -/
theorem ActiveBasis.return_load (basis : ActiveBasis U D Dₐ B C) (b : mag → ℝ) :
    Bᵀ *ᵥ b = Cᵀ *ᵥ coordinates U b := by
  rw [basis.coupling, transpose_mul, coordinates, mulVec_mulVec]

/-- The full derivative projects to the active rate and an autonomous hidden
rate, including at arbitrary restarts. Positive semidefiniteness on the
hidden space gives energy nonincrease. Strictly positive damping there is
needed for decay of every hidden start to zero. -/
theorem ActiveBasis.split_rate [Fintype vel] (basis : ActiveBasis U D Dₐ B C)
    (b : mag → ℝ) (u : vel → ℝ) :
    let db := B *ᵥ u - D *ᵥ b
    coordinates U db = C *ᵥ u - Dₐ *ᵥ coordinates U b ∧
      hidden U db = -(D *ᵥ hidden U b) := by
  intro db
  have source : Uᵀ * B = C := by
    rw [basis.coupling, ← Matrix.mul_assoc, basis.orthonormal, Matrix.one_mul]
  have projected : coordinates U db = C *ᵥ u - Dₐ *ᵥ coordinates U b := by
    simp only [db, coordinates, mulVec_sub, mulVec_mulVec, source, basis.transpose_invariant]
  have lift_damping (y : act → ℝ) : U *ᵥ (Dₐ *ᵥ y) = D *ᵥ (U *ᵥ y) := by
    simp only [mulVec_mulVec, basis.invariant]
  refine ⟨projected, ?_⟩
  unfold hidden
  rw [projected]
  simp only [db, basis.coupling, ← mulVec_mulVec, mulVec_sub, lift_damping]
  abel

/-- The two orthogonal pieces account for the original magnetic stock. -/
theorem ActiveBasis.energy_split (basis : ActiveBasis U D Dₐ B C) (b : mag → ℝ) :
    let y := coordinates U b
    let z := hidden U b
    b ⬝ᵥ b = y ⬝ᵥ y + z ⬝ᵥ z := by
  intro y z
  have lift_pair (x : mag → ℝ) (a : act → ℝ) :
      x ⬝ᵥ (U *ᵥ a) = coordinates U x ⬝ᵥ a := by
    rw [coordinates, dotProduct_mulVec, mulVec_transpose]
  have split : b = U *ᵥ y + z := by
    dsimp only [z, hidden, y]
    abel
  have norm : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
    rw [lift_pair, basis.coordinates_lift]
  have orthogonal : z ⬝ᵥ (U *ᵥ y) = 0 := by
    rw [lift_pair, basis.hidden_orthogonal b, zero_dotProduct]
  calc
    b ⬝ᵥ b = (U *ᵥ y + z) ⬝ᵥ (U *ᵥ y + z) :=
      congrArg (fun x : mag → ℝ ↦ x ⬝ᵥ x) split
    _ = y ⬝ᵥ y + z ⬝ᵥ z := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, norm, orthogonal,
        dotProduct_comm (U *ᵥ y) z, orthogonal, add_zero, zero_add]

theorem ActiveBasis.same_residue (basis : ActiveBasis U D Dₐ B C) :
    Bᵀ * B = Cᵀ * C := by
  rw [basis.coupling, transpose_mul, Matrix.mul_assoc Cᵀ Uᵀ, ← Matrix.mul_assoc Uᵀ,
    basis.orthonormal, Matrix.one_mul]

/-- A full-row-rank active factor for a rate block has exactly the rank of its
residue. A dependent factor may carry additional unobservable coordinates. -/
theorem ActiveBasis.residue_rank [Fintype vel] (basis : ActiveBasis U D Dₐ B C)
    (full : C.rank = Fintype.card act) : (Bᵀ * B).rank = Fintype.card act := by
  rw [basis.same_residue, rank_transpose_mul_self, full]

end Basis

/-- Every factor of one rate residue needs at least its rank in rows. -/
theorem factor_rank_bound [Fintype vel] (C : Matrix act vel ℝ) :
    (Cᵀ * C).rank ≤ Fintype.card act := by
  rw [rank_transpose_mul_self]
  exact C.rank_le_card_height

/-- The necessary total row budget for a distinct-rate factor representation. -/
theorem rate_factor_budget [Fintype vel] {rate : Type*} [Fintype rate] {rows : rate → Type*}
    [∀ δ, Fintype (rows δ)] (C : ∀ δ, Matrix (rows δ) vel ℝ) :
    (∑ δ, ((C δ)ᵀ * C δ).rank) ≤ ∑ δ, Fintype.card (rows δ) :=
  Finset.sum_le_sum (fun δ _ ↦ factor_rank_bound (C δ))

/-- A change of sign in the source factor preserves its residue. -/
theorem negated_factor_residue (C : Matrix act vel ℝ) : (-C)ᵀ * (-C) = Cᵀ * C := by
  rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The same sign change with old coordinates can change the signed return.
Transforming the coordinates along with the factor restores it. -/
theorem signed_initializer (C : Matrix act vel ℝ) (old : act → ℝ)
    (nonzero : Cᵀ *ᵥ old ≠ 0) :
    (-C)ᵀ *ᵥ old ≠ Cᵀ *ᵥ old ∧ (-C)ᵀ *ᵥ (-old) = Cᵀ *ᵥ old := by
  rw [transpose_neg, neg_mulVec, neg_mulVec, mulVec_neg, neg_neg]
  refine ⟨fun equal ↦ nonzero ?_, rfl⟩
  funext i
  have hi := congrFun equal i
  change -(Cᵀ *ᵥ old) i = (Cᵀ *ᵥ old) i at hi
  change (Cᵀ *ᵥ old) i = 0
  linarith

/-- info: 'Mhd.PassiveModalProjection.ActiveBasis.split_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveBasis.split_rate

/-- info: 'Mhd.PassiveModalProjection.ActiveBasis.residue_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActiveBasis.residue_rank

end Mhd.PassiveModalProjection
