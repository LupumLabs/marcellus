import Max.Hypotheses.PolyMax.Projective.Level.Basic

/-! # Transport of real phases along the tangent directions of a level -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q P : ℝ[X]}

/-- First-order change of row m when Q moves in the direction P. -/
def drift (t c : Fin n → ℝ) (α : ℝ) (Q P : ℝ[X]) (m : ℕ) : ℝ :=
  -α * ∑ j, c j * P.eval (t j) * t j ^ m / (Q.eval (t j))^(α+1)

/-- The divided difference at v is the quotient by the linear factor. -/
theorem eval_split {K : Type*} [CommRing K] (F : K[X]) (v x : K) :
    F.eval x = F.eval v + (x-v) * (F /ₘ (X - C v)).eval x := by
  conv_lhs => rw [← modByMonic_add_div F (X - C v),modByMonic_X_sub_C_eq_C_eval]
  simp

/-- A weighted sum of values is the same combination of the weighted power sums. -/
theorem sum_eval {K : Type*} [CommRing K] (s w : Fin n → K) (R : K[X]) {k : ℕ}
    (small : R.natDegree < k) :
    ∑ j, w j * R.eval (s j) = ∑ i ∈ range k, R.coeff i * ∑ j, w j * s j ^ i := by
  simp_rw [eval_eq_sum_range' small,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Testing the drift against a polynomial combines the drifts of the rows. -/
theorem drift_eval (t c : Fin n → ℝ) (α : ℝ) (Q P : ℝ[X]) {R : ℝ[X]} {k : ℕ}
    (small : R.natDegree < k) :
    -α * ∑ j, c j * P.eval (t j) * R.eval (t j) / (Q.eval (t j))^(α+1) =
      ∑ i ∈ range k, R.coeff i * drift t c α Q P i := by
  rw [show ∑ j, c j * P.eval (t j) * R.eval (t j) / (Q.eval (t j))^(α+1) =
    ∑ j, c j * P.eval (t j) / (Q.eval (t j))^(α+1) * R.eval (t j) from
    sum_congr rfl fun j _ => by ring,sum_eval t _ R small,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [drift,mul_left_comm]
  congr 2
  exact sum_congr rfl fun j _ => by ring

private theorem line (Q P : ℝ[X]) (x u : ℝ) :
    HasDerivAt (fun u : ℝ => (Q + C u * P).eval x) (P.eval x) u := by
  simp only [eval_add,eval_mul,eval_C]
  simpa using ((hasDerivAt_id u).mul_const (P.eval x)).const_add (Q.eval x)

private theorem power {x : ℝ} (pos : 0 < Q.eval x) (P : ℝ[X]) (α : ℝ) :
    HasDerivAt (fun u : ℝ => ((Q + C u * P).eval x)^α)
      (α * P.eval x * (Q.eval x)^(α-1)) 0 := by
  have h := (line Q P x 0).rpow_const (p := α) (Or.inl (by simpa using pos.ne'))
  refine h.congr_deriv ?_
  simp [mul_comm]

private theorem weighted (pos : ∀ j, 0 < Q.eval (t j)) (P : ℝ[X]) (α : ℝ) (w : Fin n → ℝ) :
    HasDerivAt (fun u : ℝ => ∑ j, w j / ((Q + C u * P).eval (t j))^α)
      (-α * ∑ j, w j * P.eval (t j) / (Q.eval (t j))^(α+1)) 0 := by
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have pw := Real.rpow_pos_of_pos (pos j) α
  have h := (hasDerivAt_const (0 : ℝ) (w j)).div (power (pos j) P α) (by simpa using pw.ne')
  refine h.congr_deriv ?_
  simp only [C_0,zero_mul,add_zero]
  rw [Real.rpow_sub_one (pos j).ne',Real.rpow_add_one (pos j).ne']
  field_simp
  ring

/-- Each row is differentiable along a line of polynomials positive at the nodes. -/
theorem row_hasDerivAt (pos : ∀ j, 0 < Q.eval (t j)) (m : ℕ) :
    HasDerivAt (fun u : ℝ => ∑ j, c j * t j ^ m / ((Q + C u * P).eval (t j))^α)
      (drift t c α Q P m) 0 := by
  refine (weighted pos P α fun j => c j * t j ^ m).congr_deriv ?_
  rw [drift]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- Directions preserving the monic degree and the first 2a+1 rows to first order. -/
def Tangent (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q P : ℝ[X]) : Prop :=
  P.natDegree < 2*a+2 ∧ ∀ m < 2*a+1, drift t c α Q P m = 0

/-- Along a tangent direction the derivative of a real phase off the nodes is
Q(v)^(α-1) times the drift of the missing row. -/
theorem transport (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    {v : ℝ} (off : ∀ j, v ≠ t j) :
    HasDerivAt (fun u : ℝ => Phase.value t c α (Q + C u * P) v)
      ((Q.eval v)^(α-1) * drift t c α Q P (2*a+1)) 0 := by
  obtain ⟨monic,size,pos,rows⟩ := h
  obtain ⟨deg,flat⟩ := tan
  have fn : (fun u : ℝ => Phase.value t c α (Q + C u * P) v) = fun u =>
      ((Q + C u * P).eval v)^α * ∑ j, c j / (v-t j) / ((Q + C u * P).eval (t j))^α := by
    funext u
    unfold Phase.value
    congr 1
    exact sum_congr rfl fun j _ => div_right_comm _ _ _
  rw [fn]
  refine ((power (pos v) P α).mul (weighted (fun j => pos (t j)) P α
    fun j => c j / (v-t j))).congr_deriv ?_
  let A := P /ₘ (X - C v)
  let B := Q /ₘ (X - C v)
  have dA : A.natDegree < 2*a+1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C v),natDegree_X_sub_C]
    omega
  have dB : B.natDegree = 2*a+1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C v),natDegree_X_sub_C,size]
    omega
  have lead : B.coeff (2*a+1) = 1 := by
    rw [← dB,coeff_natDegree,leadingCoeff_divByMonic_X_sub_C,monic.leadingCoeff]
    exact fun h => by simp [natDegree_eq_of_degree_eq_some h] at size
  have low : ∑ j, c j / (Q.eval (t j))^α * A.eval (t j) = 0 := by
    rw [sum_eval t _ A dA]
    refine sum_eq_zero fun i hi => ?_
    rw [show ∑ j, c j / (Q.eval (t j))^α * t j ^ i = ∑ j, c j * t j ^ i / (Q.eval (t j))^α from
      sum_congr rfl fun j _ => by ring,rows i (mem_range.mp hi),mul_zero]
  have high : -α * ∑ j, c j * P.eval (t j) * B.eval (t j) / (Q.eval (t j))^(α+1) =
      drift t c α Q P (2*a+1) := by
    rw [drift_eval t c α Q P (show B.natDegree < 2*a+2 by omega),sum_range_succ,lead,one_mul,
      sum_eq_zero fun i hi => by rw [flat i (mem_range.mp hi),mul_zero],zero_add]
  have term : P.eval v * ∑ j, c j / (v-t j) / (Q.eval (t j))^α -
      Q.eval v * ∑ j, c j / (v-t j) * P.eval (t j) / (Q.eval (t j))^(α+1) =
      ∑ j, c j / (Q.eval (t j))^α * A.eval (t j) -
      ∑ j, c j * P.eval (t j) * B.eval (t j) / (Q.eval (t j))^(α+1) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have ne := sub_ne_zero.mpr (off j)
    have pj := (pos (t j)).ne'
    have rj := (Real.rpow_pos_of_pos (pos (t j)) α).ne'
    have eP : P.eval v = P.eval (t j) - (t j-v) * A.eval (t j) := by
      linarith [eval_split P v (t j)]
    have eQ : Q.eval v = Q.eval (t j) - (t j-v) * B.eval (t j) := by
      linarith [eval_split Q v (t j)]
    rw [Real.rpow_add_one pj,eP,eQ]
    field_simp
    ring
  rw [low,zero_sub] at term
  simp only [C_0,zero_mul,add_zero]
  have split : (Q.eval v)^α = (Q.eval v)^(α-1) * Q.eval v := by
    rw [Real.rpow_sub_one (pos v).ne',div_mul_cancel₀ _ (pos v).ne']
  rw [← high,split]
  linear_combination (α * (Q.eval v)^(α-1)) * term

/-- A positive first-order change of the missing row raises every real phase
off the nodes. -/
theorem transport_pos (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    {v : ℝ} (off : ∀ j, v ≠ t j) (up : 0 < drift t c α Q P (2*a+1)) :
    0 < deriv (fun u : ℝ => Phase.value t c α (Q + C u * P) v) 0 := by
  rw [(transport h tan off).deriv]
  exact mul_pos (Real.rpow_pos_of_pos (h.2.2.1 v) _) up

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
