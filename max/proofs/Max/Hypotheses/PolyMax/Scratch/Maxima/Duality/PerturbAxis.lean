import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Actual

/-! # A point charge correcting a dominant critical jet

Write the negative definite matrix S of the two-point test as m I − d uuᵀ
with d nonnegative and u a unit vector. A positive charge of weight
d − m/4 on that axis changes S to m I − (m/4) uuᵀ. Its physical Hessian
is strictly negative. This works at repeated eigenvalues and at a singular
original physical Hessian, without inverting that Hessian.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbAxis

open Jet

set_option autoImplicit false
noncomputable section

/-- A rank-one description of a negative definite two by two matrix. -/
structure Axis (S : Sym) where
  u : V
  m : ℝ
  d : ℝ
  unit : dot u u = 1
  neg : m < 0
  nonneg : 0 ≤ d
  eq : S = (m, 0, m) - d • outer u

private theorem split (a b c : ℝ) :
    ∃ (m : ℝ) (u : V), (a, b, c) = (m, 0, m) - outer u := by
  let t := √((a - c) ^ 2 + 4 * b ^ 2)
  let m := (a + c + t) / 2
  have ht : t ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have ta : |a - c| ≤ t := by
    apply le_of_sq_le_sq _ tn
    rw [sq_abs, ht]
    linarith [sq_nonneg b]
  have ma : 0 ≤ m - a := by unfold m; linarith [le_abs_self (a - c)]
  have mc : 0 ≤ m - c := by unfold m; linarith [neg_le_abs (a - c)]
  have prod : (m - a) * (m - c) = b ^ 2 := by
    unfold m
    nlinarith only [ht]
  rcases ma.eq_or_lt with h | h
  · have bz : b = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← prod, ← h, zero_mul]
    refine ⟨m, (0, √(m - c)), ?_⟩
    simp [outer, Real.sq_sqrt mc, bz]
    exact (sub_eq_zero.mp h.symm).symm
  let x := √(m - a)
  have hx : x ^ 2 = m - a := Real.sq_sqrt ma
  have pos : 0 < x := Real.sqrt_pos.mpr h
  have ey : (-b / x) ^ 2 = m - c := by
    rw [div_pow, neg_sq, ← prod, hx, mul_div_cancel_left₀ _ h.ne']
  refine ⟨m, (x, -b / x), ?_⟩
  have xy : x * (-b / x) = -b := mul_div_cancel₀ _ pos.ne'
  simp [outer, hx, xy, ey]

private theorem normalize (z : V) :
    ∃ (d : ℝ) (u : V), 0 ≤ d ∧ dot u u = 1 ∧ outer z = d • outer u := by
  by_cases hz : z = 0
  · exact ⟨0, (1, 0), le_rfl, by norm_num [dot], by simp [hz, outer]⟩
  have hp := radius_pos hz
  have id : dot z z = radius z ^ 2 := by rw [dot, radius_sq, sq, sq]
  refine ⟨radius z ^ 2, (radius z)⁻¹ • z, sq_nonneg _, ?_, ?_⟩
  · simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    field_simp
    linarith only [id]
  · ext <;> simp [outer] <;> field_simp

variable {S : Sym}

/-- No choice of a distinguished eigenvector is required at a double eigenvalue. -/
theorem exists_axis (h : Neg S) : Nonempty (Axis S) := by
  obtain ⟨m, z, eq⟩ := split S.1 S.2.1 S.2.2
  obtain ⟨d, u, hd, hu, out⟩ := normalize z
  rw [out] at eq
  refine ⟨u, m, d, hu, ?_, hd, eq⟩
  have hp : (-u.2, u.1) ≠ (0 : V) := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp at h₁ h₂
    simp [dot, h₁, h₂] at hu
  have hq := h _ hp
  change S = _ at eq
  rw [eq, map_sub, map_smul, smul_eq_mul, quad_outer] at hq
  have orth' : dot u (-u.2, u.1) = 0 := by unfold dot; ring
  simp only [quad_apply, orth', zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, sub_zero] at hq
  simp only [dot] at hu
  nlinarith only [hq, congrArg (m * ·) hu]

variable (A : Axis S)

/-- Inverse-cube weight of the new pole, fixed as its distance tends to zero. -/
def Axis.strength : ℝ := A.d - A.m / 4

theorem Axis.positive : 0 < A.strength := by
  unfold Axis.strength
  linarith [A.nonneg, A.neg]

/-- The old Hessian has a strictly negative eigenvalue along the selected axis. -/
theorem Axis.rate_pos : 0 < 2 * A.d - A.m := by linarith [A.nonneg, A.neg]

theorem Axis.old (w : V) :
    quad w (hess S) = (A.m + A.d) * dot w w - 3 * A.d * dot w A.u ^ 2 := by
  have hq : quad w S = A.m * dot w w - A.d * dot w A.u ^ 2 := by
    conv_lhs => rw [A.eq]
    rw [map_sub, map_smul, smul_eq_mul, quad_outer]
    simp only [quad_apply, dot]
    ring
  have ht : tr S = 2 * A.m - A.d := by
    conv_lhs => rw [A.eq]
    have h := A.unit
    rw [map_sub, map_smul, smul_eq_mul, tr_apply, tr_apply]
    simp only [outer, sq, dot] at *
    rw [h]
    ring
  rw [quad_hess, hq, ht]
  ring

/-- Strict negativity after inserting one rank-one jet. -/
theorem Axis.improves (w : V) (hw : w ≠ 0) :
    quad w (hess S) + A.strength * (3 * dot w A.u ^ 2 - dot w w) < 0 := by
  have hp : 0 < dot w w := by
    rw [show dot w w = radius w ^ 2 by rw [dot, radius_sq, sq, sq]]
    exact pow_pos (radius_pos hw) _
  have bound : dot w A.u ^ 2 ≤ dot w w := by
    have h := A.unit
    unfold dot at *
    nlinarith only [sq_nonneg (w.1 * A.u.2 - w.2 * A.u.1),
      congrArg ((w.1 * w.1 + w.2 * w.2) * ·) h]
  rw [A.old, Axis.strength]
  have hn := mul_neg_of_neg_of_pos A.neg
    (show 0 < 5 * dot w w - 3 * dot w A.u ^ 2 by linarith)
  linarith only [hn]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbAxis
