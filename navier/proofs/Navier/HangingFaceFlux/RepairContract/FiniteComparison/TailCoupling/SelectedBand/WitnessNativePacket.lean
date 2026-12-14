import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields

/-! Change the typed packet's five divergence tensors and fifteen face multipliers from
Legendre residual coordinates to the monomial coordinates of the proven native matrix.
The two one-dimensional transforms can be applied separately to a factored divergence
block. The scalar denominators and the numbers in a particular compressed file are
inputs to its rational coefficients. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
open Matrix RangeCertificate PhysicalRTk Polynomial
open Navier.Semantics.FreeSurfacePolynomial (moment moment_add)
open Navier.Semantics.FreeSurfacePolynomialDenotation (moment_smul)
noncomputable section

/-- The packet uses the unnormalized orientation Pₙ(2t−1). -/
def packetPolynomial (n : ℕ) : ℚ[X] := ((-1 : ℚ)^n) • legendre n

theorem packetPolynomial_eval (n : ℕ) (t : ℝ) :
    ((packetPolynomial n).map (algebraMap ℚ ℝ)).eval t = mode n t := by
  have h := shiftedLegendre_eval_symm n (1-t)
  have he (b : ℝ) : (aeval b) (shiftedLegendre n) =
      ((legendre n).map (algebraMap ℚ ℝ)).eval b := by
    rw [aeval_def, legendre, eval_map, eval₂_map]
    rfl
  simp only [he, sub_sub_cancel] at h
  simpa [mode, packetPolynomial, Polynomial.smul_eq_C_mul] using h.symm

/-- Extract the nth coefficient in the ordinary shifted Legendre basis by its dual moment. -/
def residualCoordinate (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := ((2*(n : ℚ)+1) * (-1)^n) * moment (p * legendre n)
  map_add' p q := by simp only [add_mul, moment_add, mul_add]
  map_smul' a p := by simp only [smul_mul_assoc, moment_smul, smul_eq_mul, RingHom.id_apply]; ring

theorem residualCoordinate_mode (n j : ℕ) :
    residualCoordinate n (packetPolynomial j) = if n = j then 1 else 0 := by
  change ((2*(n : ℚ)+1)*(-1)^n) * moment ((((-1 : ℚ)^j) • legendre j) * legendre n) = _
  rw [smul_mul_assoc, moment_smul]
  rcases lt_trichotomy n j with hn | rfl | hj
  · rw [if_neg hn.ne, shiftedLegendre_orthogonal j _ (by simpa using hn)]
    ring
  · rw [if_pos rfl, shiftedLegendre_norm]
    have hsign : (-1 : ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    have hden : (2*(n : ℚ)+1) ≠ 0 := by positivity
    calc
      _ = ((-1 : ℚ)^n * (-1)^n) * ((2*(n : ℚ)+1)/(2*n+1)) := by ring
      _ = 1 := by rw [hsign, div_self hden, one_mul]
  · rw [if_neg hj.ne', mul_comm (legendre j), shiftedLegendre_orthogonal n _ (by simpa using hj)]
    ring

/-- The matrix entry W[n,i] is the nth Legendre coefficient of t^i. -/
def dualMonomial (n i : ℕ) : ℚ := residualCoordinate n (X^i)

theorem residualCoordinate_synthesis (n d : ℕ) (v : Fin d → ℚ) :
    residualCoordinate n (∑ i, v i • (X^i.val : ℚ[X])) = ∑ i, v i * dualMonomial n i.val := by
  simp [dualMonomial]

/-- Five divergence tensors in the order C,K00,K10,K01,K11, followed by fifteen
one-dimensional blocks in the ordering of the packet's native-transpose producer. -/
structure NativePacket (k : ℕ) where
  divergence : Fin 5 → Fin (k+1) → Fin (k+1) → ℚ
  face : Fin 15 → Fin (k+1) → ℚ

def multiplierCell : ℕ → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4

/-- Convert the monomial equation labels to the positional *packet* face block. Both
hanging halves use positive coordinate components. -/
def nativeFace (row : PhysicalRTk.Row) : Option (Fin 15 × ℕ) :=
  match row with
  | .normal 0 .west m => some (0,m)
  | .normal 0 .south m => some (1,m)
  | .normal 0 .north m => some (2,m)
  | .normal 1 .south m => some (3,m)
  | .normal 3 .south m => some (4,m)
  | .normal 3 .east m => some (5,m)
  | .normal 2 .north m => some (6,m)
  | .normal 4 .north m => some (7,m)
  | .normal 4 .east m => some (8,m)
  | .vtrace 1 3 none 0 m => some (9,m)
  | .vtrace 2 4 none 0 m => some (10,m)
  | .htrace 1 2 1 m => some (11,m)
  | .htrace 3 4 1 m => some (12,m)
  | .vtrace 0 1 (some 0) 0 m => some (13,m)
  | .vtrace 0 2 (some 1) 0 m => some (14,m)
  | _ => none

/-- Read the five divergence blocks in physical mesh order. -/
theorem nativePacket_divergence_order :
    (List.range five.rects.length).map multiplierCell = [0,1,3,2,4] := rfl

/-- All six interior and nine exterior coefficient equations have their own declared
packet block. The displayed order is the native matrix's physical face traversal. -/
theorem nativePacket_face_order (m : ℕ) :
    (five.vfaces.map fun (l,r,h) => nativeFace (.vtrace l r h 0 m)) ++
    (five.hfaces.map fun (l,r) => nativeFace (.htrace l r 1 m)) ++
    (five.exterior.map fun (c,s) => nativeFace (.normal c s m)) =
      [some (13,m), some (14,m), some (9,m), some (10,m), some (11,m), some (12,m),
       some (0,m), some (5,m), some (8,m), some (1,m), some (3,m), some (4,m),
       some (2,m), some (6,m), some (7,m)] := rfl

/-- Wᵀ on a trace or the tensor product Wᵀ ⊗ Wᵀ on a divergence block transforms
Legendre-residual multipliers to the already-verified monomial row convention. -/
def NativePacket.rebaseRow {k : ℕ} (p : NativePacket k) (row : PhysicalRTk.Row) : ℚ :=
  match row with
  | .div c a b => ∑ n, ∑ m, p.divergence (multiplierCell c) n m * dualMonomial n a * dualMonomial m b
  | row => match nativeFace row with
    | some (face,m) => ∑ n, p.face face n * dualMonomial n m
    | none => 0

def NativePacket.rebase {k : ℕ} (p : NativePacket k) (i : RangeCertificate.Row k) : ℚ :=
  p.rebaseRow (rawNativeRow k i)

theorem NativePacket.rebase_hanging {k : ℕ} (p : NativePacket k) (up : Bool) (j : Fin (k+1)) :
    p.rebase (hangingRowIndex k up j) =
      ∑ n, p.face (if up then 14 else 13) n * dualMonomial n j := by
  cases up <;> simp [NativePacket.rebase, NativePacket.rebaseRow, rawNativeRow_hanging, nativeFace]

def NativePacket.physicalTrial {k : ℕ} (p : NativePacket k) : nativeQuotient k := trial p.rebase

theorem NativePacket.physicalTrial_coe {k : ℕ} (p : NativePacket k) :
    (p.physicalTrial : PatchField) = field (trialCoeff p.rebase) := trial_coe p.rebase

/-- Separation of the two factor transforms preserves the exact dual divergence tensor. -/
theorem dual_tensor_factors {d e : ℕ} (L R : Fin d → Fin e → ℚ) (x y : ℕ) :
    (∑ n, ∑ m, (∑ t, L t n*R t m) * dualMonomial n x * dualMonomial m y) =
      ∑ t, (∑ n, L t n * dualMonomial n x) * (∑ m, R t m * dualMonomial m y) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; enter [2,m]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
