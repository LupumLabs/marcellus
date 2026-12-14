import Max.Arithmetic.DyadicJetPair
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Vandermonde

/-! Finite grids of raw evaluation columns of full rank. -/

namespace Max.Arithmetic.DyadicJetPair

open DyadicBlock Matrix Module
open scoped Kronecker

set_option autoImplicit false

variable {I : Type} [Fintype I] [DecidableEq I] {g U : ℤ}

private lemma full (N : Submodule ℤ (I → ℤ)) (v : I → I → ℤ)
    (hv : ∀ i, v i ∈ N) (hd : (Matrix.of v).det ≠ 0) :
    Nat.card ((I → ℤ) ⧸ N) ≠ 0 := by
  have hl : LinearIndependent ℤ (fun i => (⟨v i, hv i⟩ : N)) :=
    LinearIndependent.of_comp N.subtype (linearIndependent_rows_of_det_ne_zero hd)
  refine Nat.card_ne_zero.mpr ⟨inferInstance,
    N.finiteQuotientOfFreeOfRankEq (le_antisymm N.finrank_le ?_)⟩
  rw [finrank_pi]
  exact hl.fintype_card_le_finrank

/-- Evaluate the three branches at each grid point, then interpolate in the grid. -/
private lemma grid (hg : g ≠ 0) (hu : 1 < U) (M : Matrix I I ℤ)
    (hm : M.det ≠ 0) (p : I → ℕ) :
    (Matrix.of fun a b : I × Fin 3 =>
      M a.1 b.1 * unit g U (p a.1) a.2.val ^ b.2.val).det ≠ 0 := by
  let V := vandermonde (fun z : Fin 3 => U ^ z.val)
  have hv : V.det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr fun _ _ e =>
      Fin.ext ((pow_right_strictMono₀ hu).injective e)
  let d := fun a : I × Fin 3 => (g ^ p a.1) ^ a.2.val
  have eq : (Matrix.of fun a b : I × Fin 3 =>
        M a.1 b.1 * unit g U (p a.1) a.2.val ^ b.2.val) =
      ((1 : Matrix I I ℤ) ⊗ₖ V) * diagonal d * (M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)) := by
    ext ⟨x, z⟩ ⟨i, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.mul_diagonal, Matrix.one_apply, V, d,
      vandermonde_apply, unit, mul_pow]
    ring
  rw [eq, det_mul, det_mul, det_diagonal, det_kronecker, det_kronecker, det_one, det_one]
  simp [Finset.prod_ne_zero_iff, d, hg, hm, hv]

private def powers (n : ℕ) := vandermonde (fun x : Fin n => (x.val : ℤ))

private lemma powers_det (n : ℕ) : (powers n).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr fun _ _ e => Fin.ext (Int.ofNat_injective e)

theorem A_full (n : ℕ) (hg : g ≠ 0) (hu : 1 < U) :
    Nat.card ((Index n → ℤ) ⧸ A n g U) ≠ 0 := by
  apply full _ (fun i => col n g U i.1.val i.2.val) (fun i => col_mem _ _ _ _ _)
  exact grid hg hu (powers n) (powers_det n) Fin.val

theorem H_full (n : ℕ) (hg : g ≠ 0) (hu : 1 < U) :
    Nat.card ((PairIndex n → ℤ) ⧸ H n g U) ≠ 0 := by
  apply full _ (fun i => pair n g U i.1.val i.2.1.val i.2.2.val)
    (fun i => pair_mem _ _ _ _ _ _)
  rw [← det_submatrix_equiv_self (Equiv.prodAssoc (Fin n) (Fin n) (Fin 3))]
  exact grid hg hu (powers n ⊗ₖ powers n)
    (by simp [det_kronecker, powers_det]) (fun x => x.1.val + x.2.val)

end Max.Arithmetic.DyadicJetPair
