import Max.Arithmetic.DyadicJetWeighted
import Max.Arithmetic.DyadicJetElimination

/-!
# Interleaving the even-order operator

Apply the same lower basis to both channels. Each edge then acts by
the same scalar in both directions. The resulting recursion is the
integral chain of paired pivots.
-/

namespace Max.Arithmetic.DyadicJetInterleave

open Matrix DyadicJetWeighted DyadicJetElimination

noncomputable section

set_option autoImplicit false

variable {R : Type*} [CommRing R] {n : ℕ}

private abbrev Square (R : Type*) (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) R

/-- The two channels after reversal of each scalar output. -/
def action (c : R) (f : ℕ → R) (x : Vectors R n) : Vectors R n :=
  let H := hankel (n+1) f
  fun i => ((shifted c H *ᵥ fun j => (x j).1) i,
    2 * (H *ᵥ fun j => (x j).1) i + (shifted (c+4) H *ᵥ fun j => (x j).2) i)

private def both (A : Square R n) (x : Vectors R n) : Vectors R n :=
  fun i => ((A *ᵥ fun j => (x j).1) i, (A *ᵥ fun j => (x j).2) i)

private def basis (A B : Square R n) (ab : A * B = 1) (ba : B * A = 1) :
    Vectors R n ≃ₗ[R] Vectors R n where
  toFun := both A
  invFun := both B
  left_inv x := by ext i <;> simp [both, mulVec_mulVec, ba]
  right_inv x := by ext i <;> simp [both, mulVec_mulVec, ab]
  map_add' x y := by
    ext i <;> simp [both, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext i <;> simp [both, mulVec, dotProduct, Finset.mul_sum, mul_left_comm a]

private def coupled (T D : Square R n) (x : Vectors R n) : Vectors R n :=
  fun i => ((T *ᵥ fun j => (x j).1) i,
    ((2 : R) • (D *ᵥ fun j => (x j).1) +
      (T *ᵥ fun j => (x j).2) + (4 : R) • (D *ᵥ fun j => (x j).2)) i)

private theorem conjugate (A B : Square R n) (c : R) (f : ℕ → R) (x : Vectors R n) :
    both A (action c f (both B x)) =
    coupled (A * shifted c (hankel (n+1) f) * B) (A * hankel (n+1) f * B) x := by
  have shift : shifted (c+4) (hankel (n+1) f) =
      shifted c (hankel (n+1) f) + (4 : R) • hankel (n+1) f := by
    ext i j
    simp only [shifted, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have sep : action c f (both B x) = coupled (shifted c (hankel (n+1) f))
      (hankel (n+1) f) (both B x) := by
    ext i <;> simp [action, coupled, shift, add_mulVec, smul_mulVec, add_assoc]
  rw [sep]
  ext i <;> simp only [both, coupled, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]

private def entry (d u : ℕ → R) (i j : ℕ) (z : Pair R) : Pair R :=
  if i = j then d i • pivot (u i) z
  else if i+1 = j then d j • z
  else if j+1 = i then d i • z else 0

private theorem chain_sum (n : ℕ) (d u : ℕ → R) (x : Vectors R n) (i : Fin (n+1)) :
    chain n d (pivot ∘ u) x i = ∑ j, entry d u i.val j.val (x j) := by
  induction n generalizing d u with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp [chain, entry]
  | succ n ih =>
    rw [chain, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.sum_univ_succ]
      simp [entry]
    | succ i =>
      rw [Fin.cons_succ, Pi.add_apply]
      change chain n (d ∘ Nat.succ) (pivot ∘ (u ∘ Nat.succ)) (Fin.tail x) i +
        (Pi.single 0 (d 1 • x 0) : Vectors R n) i = _
      rw [ih, add_comm, Pi.single_apply]
      congr 1
      · by_cases eq : i = 0
        · simp [entry, eq]
        have ne : i.val ≠ 0 := fun h => eq (Fin.ext h)
        simp [entry, eq, ne]
      apply Finset.sum_congr rfl
      intro j _
      simp [entry, Fin.tail]

private theorem coupled_chain (T : Square R n) (d u : ℕ → R)
    (ht : ∀ i j, T i j =
      if i = j then u i.val * d i.val
      else if i.val+1 = j.val then d j.val
      else if j.val+1 = i.val then d i.val else 0)
    (x : Vectors R n) :
    coupled T (Matrix.diagonal fun i => d i.val) x = chain n d (pivot ∘ u) x := by
  funext i
  rw [chain_sum]
  let D : Square R n := Matrix.diagonal fun i => d i.val
  have eq (j : Fin (n+1)) : entry d u i.val j.val (x j) =
      (T i j * (x j).1,
        2 * (D i j * (x j).1) + T i j * (x j).2 + 4 * (D i j * (x j).2)) := by
    simp only [ht, entry, Fin.val_inj, D, Matrix.diagonal_apply]
    split_ifs <;> ext <;> simp [pivot] <;> ring
  simp_rw [eq]
  apply Prod.ext <;>
    simp only [coupled, D, Prod.fst_sum, Prod.snd_sum, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec, dotProduct, Finset.sum_add_distrib, Finset.mul_sum]

private def pad (a : Fin (n+1) → R) (i : ℕ) : R :=
  if h : i < n+1 then a ⟨i, h⟩ else 0

private theorem pad_val (a : Fin (n+1) → R) (i : Fin (n+1)) : pad a i.val = a i :=
  dif_pos i.isLt

/-- The even-order reversed operator is equivalent over R to the paired
scalar diagonal. No pivot is inverted in R. -/
theorem assemble (units : ∀ x : R, IsUnit (1 + 2*x))
    (c : R) (hc : 128 ∣ c - 64) (f : ℕ → R)
    {L : Matrix (Fin (n+1)) (Fin (n+1)) R} {d : Fin (n+1) → R}
    (low : Lower 128 L) (ldl : hankel (n+1) f = L * Matrix.diagonal d * Lᵀ)
    (gap : ∀ i : Fin n, d i.castSucc * 2^14 ∣ d i.succ) :
    ∃ P Q : Vectors R n ≃ₗ[R] Vectors R n,
      ∀ x, action c f (Q x) = P (fun i => pairDiag (d i) (x i)) := by
  obtain ⟨u, mod, tri⟩ := hankel_shift low d f c ldl
  have residues (i : ℕ) (hi : i ≤ n) : 128 ∣ pad u i - 64 := by
    have h := dvd_add (mod ⟨i, by omega⟩) hc
    simpa [pad, show i < n+1 by omega] using h
  have gaps (i : ℕ) (hi : i < n) : pad d i * 2^14 ∣ pad d (i+1) := by
    let j : Fin n := ⟨i, hi⟩
    change pad d j.castSucc.val * 2^14 ∣ pad d j.succ.val
    rw [pad_val, pad_val]
    exact gap j
  obtain ⟨P, Q, h⟩ := diagonalize_pivots units n (pad d) (pad u) residues gaps
  have unit : IsUnit L.det := by
    rw [det_of_lowerTriangular L (fun i j lt => low.above i j lt)]
    simp [low.diag]
  have ab := Matrix.nonsing_inv_mul L unit
  have ba := Matrix.mul_nonsing_inv L unit
  have abt : L⁻¹ᵀ * Lᵀ = 1 := by rw [← transpose_mul, ba, transpose_one]
  have bat : Lᵀ * L⁻¹ᵀ = 1 := by rw [← transpose_mul, ab, transpose_one]
  have diag : L⁻¹ * hankel (n+1) f * L⁻¹ᵀ = Matrix.diagonal d := by
    rw [ldl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ab, Matrix.one_mul,
      Matrix.mul_assoc, bat, Matrix.mul_one]
  have identify (x : Vectors R n) :
      both L⁻¹ (action c f (both L⁻¹ᵀ x)) = chain n (pad d) (pivot ∘ pad u) x := by
    rw [conjugate, diag]
    have ht := coupled_chain (L⁻¹ * shifted c (hankel (n+1) f) * L⁻¹ᵀ) (pad d) (pad u)
      (by simpa only [pad_val] using tri) x
    simpa only [pad_val] using ht
  refine ⟨P.trans (basis L⁻¹ L ab ba).symm, Q.trans (basis L⁻¹ᵀ Lᵀ abt bat), ?_⟩
  intro x
  apply (basis L⁻¹ L ab ba).injective
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change both L⁻¹ (action c f (both L⁻¹ᵀ (Q x))) = _
  rw [identify, h]
  apply congrArg P
  funext i
  exact congrArg (fun t => pairDiag t (x i)) (pad_val d i)

end
end Max.Arithmetic.DyadicJetInterleave
