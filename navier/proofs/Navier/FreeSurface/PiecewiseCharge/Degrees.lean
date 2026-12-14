import Navier.FreeSurface.PiecewiseCharge.Charges

/-! Spatial bounds needed by the fixed ten-coefficient moment chart. Time is
represented by exactly three power coefficients, so products have time degree four.
-/

namespace Navier.FreeSurface.PiecewiseCharge

open Polynomial PiecewisePolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def HasDegree (n : Nat) (p : Pieces) : Prop := ∀ e,(p e).natDegree ≤ n

theorem HasDegree.mono {n m : Nat} {p : Pieces} (h : HasDegree n p) (hn : n ≤ m) :
    HasDegree m p := fun e => (h e).trans hn

theorem HasDegree.constants (n : Nat) (a : ℚ) : HasDegree n (constants a) := by
  intro e
  change (C a : Polynomial ℚ).natDegree ≤ n
  simpa only [natDegree_C] using Nat.zero_le n

theorem HasDegree.zero (n : Nat) : HasDegree n (0 : Pieces) := by intro e; simp

theorem HasDegree.add {n : Nat} {p q : Pieces} (hp : HasDegree n p) (hq : HasDegree n q) :
    HasDegree n (p+q) := fun e => (natDegree_add_le _ _).trans (max_le (hp e) (hq e))

theorem HasDegree.sub {n : Nat} {p q : Pieces} (hp : HasDegree n p) (hq : HasDegree n q) :
    HasDegree n (p-q) := fun e => (natDegree_sub_le _ _).trans (max_le (hp e) (hq e))

theorem HasDegree.smul {n : Nat} {p : Pieces} (hp : HasDegree n p) (a : ℚ) :
    HasDegree n (a • p) := by
  intro e
  exact (natDegree_smul_le _ _).trans (hp e)

theorem HasDegree.derivative {n : Nat} {p : Pieces} (hp : HasDegree (n+1) p) :
    HasDegree n (derivativePieces p) := by
  intro e
  apply (natDegree_C_mul_le _ _).trans
  exact (natDegree_derivative_le _).trans (by have h := hp e; omega)

theorem HasDegree.forward {n : Nat} {p : Pieces} (hp : HasDegree n p) :
    HasDegree (n+1) (forwardPieces p) := by
  intro e
  exact (primitive_degree _ _ _).trans (Nat.add_le_add_right (hp e) 1)

theorem HasDegree.tail {n : Nat} {p : Pieces} (hp : HasDegree n p) :
    HasDegree (n+1) (tailPieces p) :=
  (HasDegree.constants _ _).sub hp.forward

theorem HasDegree.rate {n : Nat} {a : Fin 3 → Pieces} (ha : ∀ i,HasDegree n (a i))
    (D : ℚ) (i : Fin 3) : HasDegree n (ratePowers D a i) := by
  fin_cases i
  · exact (ha 1).smul _
  · exact (ha 2).smul _
  · exact HasDegree.zero _

theorem BlockData.V_degree (b : BlockData) (i : Fin 3) : HasDegree 6 (b.V i) :=
  fun e => primal_degree _ e

theorem BlockData.rotation_degree (b : BlockData) (i : Fin 3) : HasDegree 6 (b.rotation i) :=
  fun e => primal_degree _ e

theorem BlockData.Z_degree (b : BlockData) (i : Fin 3) : HasDegree 8 (b.Z i) :=
  fun e => dual_degree _ e

theorem BlockData.ZB_degree (b : BlockData) (i : Fin 3) : HasDegree 8 (b.ZB i) :=
  fun e => dual_degree _ e

theorem BlockData.W_degree (b : BlockData) (i : Fin 3) : HasDegree 7 (b.W i) :=
  (b.V_degree i).forward

theorem BlockData.Vt_degree (b : BlockData) (i : Fin 3) : HasDegree 6 (b.Vt i) :=
  HasDegree.rate b.V_degree b.duration i

theorem BlockData.Wt_degree (b : BlockData) (i : Fin 3) : HasDegree 7 (b.Wt i) :=
  (b.Vt_degree i).forward

theorem BlockData.Bt_degree (b : BlockData) (i : Fin 3) : HasDegree 6 (b.Bt i) :=
  HasDegree.rate b.rotation_degree b.duration i

theorem BlockData.beta_degree (b : BlockData) (i : Fin 3) : HasDegree 8 (b.beta i) := by
  have hH : HasDegree 8 (derivativePieces (b.V i)+b.physical.Q • b.W i) :=
    ((b.V_degree i).derivative.mono (by omega)).add ((b.W_degree i).mono (by omega) |>.smul _)
  exact ((HasDegree.constants 8 _).sub (hH.smul _)).add (b.Z_degree i)

theorem BlockData.alpha_degree (b : BlockData) (i : Fin 3) : HasDegree 9 (b.alpha i) := by
  have hv := (b.V_degree i).mono (by omega : 6 ≤ 9)
  have hvt := (b.Vt_degree i).mono (by omega : 6 ≤ 9)
  have hwt := (b.Wt_degree i).tail.mono (by omega : 8 ≤ 9)
  have hone := (HasDegree.constants 0 1).tail.mono (by omega : 1 ≤ 9)
  have hz := (b.Z_degree i).derivative.mono (by omega : 7 ≤ 9)
  have hzt := (b.Z_degree i).tail
  exact ((((((HasDegree.constants 9 _).sub (hvt.smul _)).sub (hv.smul _)).sub
    (hwt.smul _)).sub (hone.smul _)).add hz).sub (hzt.smul _)

theorem BlockData.fluxA_degree (b : BlockData) (i : Fin 3) : HasDegree 8 (b.fluxA i) :=
  ((HasDegree.constants 8 _).sub
    (((b.rotation_degree i).derivative.mono (by omega : 5 ≤ 8)).smul _)).add (b.ZB_degree i)

theorem BlockData.fluxB_degree (b : BlockData) (i : Fin 3) : HasDegree 7 (b.fluxB i) :=
  (((b.Bt_degree i).mono (by omega : 6 ≤ 7) |>.smul _).add
    ((b.rotation_degree i).mono (by omega : 6 ≤ 7) |>.smul _) |>.smul _).add
      (b.ZB_degree i).derivative

theorem BlockData.alpha_square_degree (b : BlockData) (i : Fin 3) (e : Fin 9) :
    ((b.alpha i e)^2).natDegree ≤ 18 := by
  rw [pow_two]
  exact (natDegree_mul_le).trans (Nat.add_le_add (b.alpha_degree i e) (b.alpha_degree i e))

end
end Navier.FreeSurface.PiecewiseCharge
