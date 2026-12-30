import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSurplus
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRows

/-! # Size of the incidence coefficient matrix

At side K = d·12^m the degree cutoff is 3mK. The top d layers cover
at most a sixth of the output box. Lower rows are matched by shifts
of the given incidence equation, leaving at least half a box in excess.
The ratio of all rows to the surplus is at most 2^(4m+1).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLayers

open Height Dependence Dependence.Simplex Finset

set_option autoImplicit false

def width (m d : ℕ) := d * 12 ^ m

def ceiling (m d : ℕ) := m * (3 * width m d)

def indexBits (m e : ℕ) := (4 + e) * m + 1

def loss (m : ℕ) := 2 ^ (4 * m + 1)

variable {m d e : ℕ}

theorem positive (hd : 0 < d) (m : ℕ) : 0 < width m d := by unfold width; positivity

theorem enough (hm : 0 < m) :
    2 * (d * (2 ^ (m + m - 1) * (3 * width m d) ^ (m - 1))) ≤ width m d ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let K := width (k + 1) d
  have eq : K = d * (12 ^ k * 12) := by unfold K width; rw [pow_succ]
  rw [show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
  change 2 * (d * (4 ^ k * 2 * (3 * K) ^ k)) ≤ K ^ (k + 1)
  rw [mul_pow, pow_succ]
  have h : (4 : ℕ) ^ k * 3 ^ k = 12 ^ k := (mul_pow 4 3 k).symm
  calc
    _ = 4 * d * (4 ^ k * 3 ^ k) * K ^ k := by ring
    _ = 4 * d * 12 ^ k * K ^ k := by rw [h]
    _ ≤ K * K ^ k := Nat.mul_le_mul_right _ (by rw [eq]; nlinarith)
    _ = _ := mul_comm ..

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def columns (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) :=
  width (Fintype.card σ) d ^ Fintype.card σ +
    (rows σ (ceiling (Fintype.card σ) d - d)).card

theorem surplus (hm : 0 < Fintype.card σ) (hd : 0 < d) :
    let m := Fintype.card σ
    width m d ^ m ≤ 2 * (columns σ d - (rows σ (ceiling m d)).card) := by
  intro m
  have sub : rows σ (ceiling m d - d) ⊆ rows σ (ceiling m d) :=
    fun _ h => mem_rows.mpr ((mem_rows.mp h).trans (Nat.sub_le _ _))
  have bd := (Nat.mul_le_mul_left 2 (layer_bound σ hm
    (Nat.mul_pos (by decide : 0 < 3) (positive hd m)) d)).trans (enough hm)
  have eq := card_sdiff_add_card_eq_card sub
  change 2 * (rows σ (ceiling m d) \ rows σ (ceiling m d - d)).card ≤ width m d ^ m at bd
  change width m d ^ m ≤ 2 * (width m d ^ m + (rows σ (ceiling m d - d)).card -
    (rows σ (ceiling m d)).card)
  omega

theorem count (σ : Type) [Fintype σ] [DecidableEq σ] (hd : 0 < d) :
    let m := Fintype.card σ
    (rows σ (ceiling m d)).card ≤ 16 ^ m * width m d ^ m := by
  intro m
  let K := width m d
  have hp := positive hd m
  have sub : rows σ (ceiling m d) ⊆ rows σ (Quadratic.cap σ (3 * K)) :=
    fun _ h => mem_rows.mpr ((mem_rows.mp h).trans (Nat.mul_le_mul_right _ (Nat.le_succ m)))
  have step := HeightRows.count σ (3 * K)
  rw [Fintype.card_coe] at step
  rw [← mul_pow]
  exact (card_le_card sub).trans (step.trans (Nat.pow_le_pow_left (by unfold K; omega) _))

theorem estimates (hm : 0 < Fintype.card σ) (hd : 0 < d)
    (upper : width (Fintype.card σ) d ≤ 2 ^ e) :
    let m := Fintype.card σ
    let v := (rows σ (ceiling m d)).card
    columns σ d ≤ 2 ^ indexBits m e ∧ v < columns σ d ∧ v ≤ loss m * (columns σ d - v) := by
  intro m v
  let K := width m d
  have sur : K ^ m ≤ 2 * (columns σ d - v) := surplus hm hd
  have bd : v ≤ 16 ^ m * K ^ m := count σ hd
  have pos : 0 < K ^ m := Nat.pow_pos (positive hd m)
  refine ⟨?_, by omega, ?_⟩
  · have sub : rows σ (ceiling m d - d) ⊆ rows σ (ceiling m d) :=
      fun _ h => mem_rows.mpr ((mem_rows.mp h).trans (Nat.sub_le _ _))
    have up : columns σ d ≤ K ^ m + v := Nat.add_le_add_left (card_le_card sub) _
    have one : K ^ m ≤ 16 ^ m * K ^ m := Nat.le_mul_of_pos_left _ (by positivity)
    refine (up.trans (show K ^ m + v ≤ 16 ^ m * K ^ m * 2 by omega)).trans ?_
    rw [indexBits, pow_succ, pow_mul, pow_add, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _))
  refine bd.trans ((Nat.mul_le_mul_left _ sur).trans_eq ?_)
  rw [loss, pow_succ, pow_mul, mul_assoc]
  rfl

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLayers
