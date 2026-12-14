import Navier.Stokes3Analytic.FiniteWaveResponse.Resolvent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel

/-! A fixed finite response bounds the exact Schur pencil throughout a half-plane.
Block elimination returns the reconstructed vector in the strong domain. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.FiniteWaveResponse

open ContinuousLinearMap

noncomputable section

variable {D Q M : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup M]

section Normed

variable [NormedSpace ℂ M]

/-- The full spectral pencil from the mean and strong complement domain to the physical space. -/
def blockPencil (j H : D →L[ℂ] Q) (A : M →L[ℂ] M) (B : M →L[ℂ] Q) (C : Q →L[ℂ] M)
    (z : ℂ) : M × D →L[ℂ] M × Q :=
  ((shift (ContinuousLinearMap.id ℂ M) A z).coprod (-(C.comp j))).prod
    ((-B).coprod (shift j H z))

theorem blockPencil_apply (j H : D →L[ℂ] Q) (A : M →L[ℂ] M) (B : M →L[ℂ] Q)
    (C : Q →L[ℂ] M) (z : ℂ) (x : M) (u : D) :
    blockPencil j H A B C z (x, u) =
      (shift (ContinuousLinearMap.id ℂ M) A z x - C (j u), shift j H z u - B x) := by
  change (shift (ContinuousLinearMap.id ℂ M) A z x + -C (j u), -B x + shift j H z u) = _
  simp only [sub_eq_add_neg, add_comm (-(B x))]

/-- The exact Schur pencil eliminates the strong complement using its inverse `R`. -/
def schurPencil (j : D →L[ℂ] Q) (A : M →L[ℂ] M) (B : M →L[ℂ] Q) (C : Q →L[ℂ] M)
    (z : ℂ) (R : Q →L[ℂ] D) : M →L[ℂ] M :=
  shift (ContinuousLinearMap.id ℂ M) A z - C.comp ((j.comp R).comp B)

/-- The same strong-domain response supplies the correction at every resolvent parameter. -/
theorem response_identity (j H : D →L[ℂ] Q) (B : M →L[ℂ] Q) (Y : M →L[ℂ] D)
    (z : ℂ) (E : D ≃L[ℂ] Q) (hE : E.toContinuousLinearMap = shift j H z) :
    E.symm.toContinuousLinearMap.comp B =
      Y - z • E.symm.toContinuousLinearMap.comp (j.comp Y) +
        E.symm.toContinuousLinearMap.comp (B + H.comp Y) := by
  ext x
  have hy := congrArg (fun P : D →L[ℂ] Q => P (Y x)) hE
  change E (Y x) = z • j (Y x) - H (Y x) at hy
  have hY : E.symm (z • j (Y x) - H (Y x)) = Y x := by rw [← hy, E.symm_apply_apply]
  have hY' : Y x - z • E.symm (j (Y x)) = -E.symm (H (Y x)) := by
    rw [map_sub, map_smul] at hY
    calc
      Y x - z • E.symm (j (Y x)) =
          (z • E.symm (j (Y x)) - E.symm (H (Y x))) - z • E.symm (j (Y x)) :=
        congrArg (· - z • E.symm (j (Y x))) hY.symm
      _ = -E.symm (H (Y x)) := by abel
  simp only [comp_apply, add_apply, sub_apply, smul_apply, ContinuousLinearEquiv.coe_coe]
  rw [hY', map_add]
  abel

/-- Schur reconstruction constructs both directions of a bounded equivalence. -/
theorem blockEquiv_of_schur (j H : D →L[ℂ] Q) (A : M →L[ℂ] M) (B : M →L[ℂ] Q)
    (C : Q →L[ℂ] M) (z : ℂ) (E : D ≃L[ℂ] Q) (S : M ≃L[ℂ] M)
    (hE : E.toContinuousLinearMap = shift j H z)
    (hS : S.toContinuousLinearMap = schurPencil j A B C z E.symm.toContinuousLinearMap) :
    ∃ U : (M × D) ≃L[ℂ] (M × Q), U.toContinuousLinearMap = blockPencil j H A B C z ∧
      ∀ p q, U.symm (p, q) =
        (S.symm (p + C (j (E.symm q))), E.symm (q + B (S.symm (p + C (j (E.symm q)))))) := by
  let first := S.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ M).coprod (C.comp (j.comp E.symm.toContinuousLinearMap)))
  let second := E.symm.toContinuousLinearMap.comp (snd ℂ M Q + B.comp first)
  let inverse := first.prod second
  have htail (q : Q) : shift j H z (E.symm q) = q := by
    rw [← hE, ContinuousLinearEquiv.coe_coe, E.apply_symm_apply]
  have htail' (u : D) : E.symm (shift j H z u) = u := by
    rw [← hE, ContinuousLinearEquiv.coe_coe, E.symm_apply_apply]
  have hschur (x : M) :
      shift (ContinuousLinearMap.id ℂ M) A z x - C (j (E.symm (B x))) = S x :=
    (congrArg (fun P : M →L[ℂ] M => P x) hS).symm
  have hleft : Function.LeftInverse inverse (blockPencil j H A B C z) := by
    rintro ⟨x, u⟩
    rw [blockPencil_apply]
    let p := shift (ContinuousLinearMap.id ℂ M) A z x - C (j u)
    let q := shift j H z u - B x
    have hq : E.symm q = u - E.symm (B x) := by simp only [q, map_sub, htail']
    have hp : p + C (j (E.symm q)) = S x := by
      rw [hq, ← hschur]
      simp only [p, map_sub]
      abel
    have hqb : q + B x = shift j H z u := sub_add_cancel _ _
    change (S.symm (p + C (j (E.symm q))), E.symm (q + B (S.symm (p + C (j (E.symm q)))))) = (x, u)
    rw [hp, S.symm_apply_apply, hqb, htail']
  have hright : Function.RightInverse inverse (blockPencil j H A B C z) := by
    rintro ⟨p, q⟩
    let x := S.symm (p + C (j (E.symm q)))
    change blockPencil j H A B C z (x, E.symm (q + B x)) = (p, q)
    rw [blockPencil_apply]
    refine Prod.ext ?_ ?_
    · calc
        shift (ContinuousLinearMap.id ℂ M) A z x - C (j (E.symm (q + B x))) =
            (shift (ContinuousLinearMap.id ℂ M) A z x - C (j (E.symm (B x)))) - C (j (E.symm q)) := by
          simp only [map_add]
          abel
        _ = p := by rw [hschur, show S x = p + C (j (E.symm q)) from S.apply_symm_apply _,
          add_sub_cancel_right]
    · rw [htail, add_sub_cancel_right]
  let U : (M × D) ≃L[ℂ] (M × Q) :=
    { toLinearEquiv :=
        { (blockPencil j H A B C z).toLinearMap with
          invFun := inverse
          left_inv := hleft
          right_inv := hright }
      continuous_toFun := (blockPencil j H A B C z).continuous
      continuous_invFun := inverse.continuous }
  exact ⟨U, rfl, fun _ _ => rfl⟩

private theorem comp_bound {X W Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (F : W →L[ℂ] Z) (G : X →L[ℂ] W) {f g : ℝ} (hF : ‖F‖ ≤ f) (hG : ‖G‖ ≤ g) :
    ‖F.comp G‖ ≤ f * g :=
  (F.opNorm_comp_le G).trans (mul_le_mul hF hG (norm_nonneg _) ((norm_nonneg _).trans hF))

/-- Only the inverse-weighted comparison error is charged against the unit margin. -/
theorem norm_preconditioned_schur_le (j H : D →L[ℂ] Q) (A T : M →L[ℂ] M)
    (B : M →L[ℂ] Q) (C : Q →L[ℂ] M) (Y : M →L[ℂ] D) (z : ℂ)
    (E : D ≃L[ℂ] Q) (V : M ≃L[ℂ] M) {g d returnCap responseCap t r a : ℝ}
    (hE : E.toContinuousLinearMap = shift j H z)
    (hV : V.toContinuousLinearMap = shift (ContinuousLinearMap.id ℂ M) T z)
    (hR : ‖j.comp E.symm.toContinuousLinearMap‖ ≤ 1 / g)
    (hK : ‖V.symm.toContinuousLinearMap‖ ≤ 1 / d)
    (hC : ‖C‖ ≤ returnCap) (hY : ‖j.comp Y‖ ≤ responseCap) (ht : ‖T‖ ≤ t)
    (hr : ‖B + H.comp Y‖ ≤ r) (ha : ‖A + C.comp (j.comp Y) - T‖ ≤ a) :
    ‖V.symm.toContinuousLinearMap.comp
        (schurPencil j A B C z E.symm.toContinuousLinearMap - V.toContinuousLinearMap)‖ ≤
      returnCap * responseCap / g * (1 + t / d) + (a + returnCap * r / g) / d := by
  let R := j.comp E.symm.toContinuousLinearMap
  let K := V.symm.toContinuousLinearMap
  let X := j.comp Y
  let defect := B + H.comp Y
  let error := A + C.comp X - T
  have hzk : ‖z • K‖ ≤ 1 + t / d := calc
    ‖z • K‖ = ‖ContinuousLinearMap.id ℂ M + K.comp T‖ :=
      congrArg norm (smul_comparisonInverse_eq T z V hV)
    _ ≤ ‖ContinuousLinearMap.id ℂ M‖ + ‖K.comp T‖ := norm_add_le _ _
    _ ≤ 1 + t / d := by
      rw [div_eq_mul_one_div t d, mul_comm t]
      exact add_le_add norm_id_le (comp_bound K T hK ht)
  have hx : R.comp B = X - z • R.comp X + R.comp defect := by
    change (j.comp E.symm.toContinuousLinearMap).comp B = _
    rw [comp_assoc, response_identity j H B Y z E hE]
    simp only [R, X, defect, comp_add, comp_sub, comp_smul, comp_assoc]
  have hdiff : K.comp (schurPencil j A B C z E.symm.toContinuousLinearMap - V.toContinuousLinearMap) =
      (z • K).comp (C.comp (R.comp X)) - K.comp (C.comp (R.comp defect)) - K.comp error := by
    rw [schurPencil, hV, show (j.comp E.symm.toContinuousLinearMap).comp B = R.comp B from rfl, hx]
    simp only [shift, error, comp_sub, comp_add, comp_smul, smul_comp]
    abel
  calc
    ‖K.comp (schurPencil j A B C z E.symm.toContinuousLinearMap - V.toContinuousLinearMap)‖ =
        ‖(z • K).comp (C.comp (R.comp X)) - K.comp (C.comp (R.comp defect)) - K.comp error‖ :=
      congrArg norm hdiff
    _ ≤ ‖(z • K).comp (C.comp (R.comp X))‖ + ‖K.comp (C.comp (R.comp defect))‖ + ‖K.comp error‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 + t / d) * (returnCap * (1 / g * responseCap)) +
        1 / d * (returnCap * (1 / g * r)) + 1 / d * a := by
      exact add_le_add (add_le_add (comp_bound (z • K) _ hzk (comp_bound C _ hC (comp_bound R X hR hY)))
        (comp_bound K _ hK (comp_bound C _ hC (comp_bound R defect hR hr)))) (comp_bound K error hK ha)
    _ = returnCap * responseCap / g * (1 + t / d) + (a + returnCap * r / g) / d := by ring

private theorem exists_equiv_of_preconditioned_close [CompleteSpace M]
    (S : M →L[ℂ] M) (V : M ≃L[ℂ] M)
    (h : ‖V.symm.toContinuousLinearMap.comp (S - V.toContinuousLinearMap)‖ < 1) :
    ∃ U : M ≃L[ℂ] M, U.toContinuousLinearMap = S := by
  let K := V.symm.toContinuousLinearMap
  let G := V.toContinuousLinearMap
  have hGK : G * K = 1 := V.toUnit.val_inv
  have hdef : IsUnit (1 + K * (S - G)) := by
    have hneg : ‖-(K * (S - G))‖ < 1 := by
      rw [norm_neg, mul_def]
      exact h
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg
  have hfact : S = G * (1 + K * (S - G)) := by
    rw [mul_add, mul_one, ← mul_assoc, hGK, one_mul, add_sub_cancel]
  have hS : IsUnit S := by rw [hfact]; exact IsUnit.mul ⟨V.toUnit, rfl⟩ hdef
  obtain ⟨u, hu⟩ := hS
  exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩

end Normed

/-- The fixed response and strict comparison budget invert the full pencil at every point
of the closed half-plane, in the physical norm and with reconstruction into the strong domain. -/
theorem halfPlane_block_resolvent [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (j H : D →L[ℂ] Q) (A T : M →L[ℂ] M) (B : M →L[ℂ] Q) (C : Q →L[ℂ] M)
    (Y : M →L[ℂ] D) {c μ σ returnCap responseCap t r a : ℝ}
    (_hσc : σ < c) (hσμ : σ < μ)
    (hT : ∀ x, (inner ℂ x (T x)).re ≤ -μ * ‖x‖ ^ 2)
    (hQ : ∀ z : ℂ, -σ ≤ z.re → ∃ E : D ≃L[ℂ] Q, E.toContinuousLinearMap = shift j H z ∧
      ‖j.comp E.symm.toContinuousLinearMap‖ ≤ 1 / (c - σ))
    (hC : ‖C‖ ≤ returnCap) (hY : ‖j.comp Y‖ ≤ responseCap) (ht : ‖T‖ ≤ t)
    (hr : ‖B + H.comp Y‖ ≤ r) (ha : ‖A + C.comp (j.comp Y) - T‖ ≤ a)
    (hstrict : returnCap * responseCap / (c - σ) * (1 + t / (μ - σ)) +
        (a + returnCap * r / (c - σ)) / (μ - σ) < 1) :
    ∀ z : ℂ, -σ ≤ z.re →
      ∃ U : (M × D) ≃L[ℂ] (M × Q), U.toContinuousLinearMap = blockPencil j H A B C z := by
  letI := FiniteDimensional.complete ℂ M
  intro z hz
  obtain ⟨E, hE, hR⟩ := hQ z hz
  obtain ⟨V, hV, hK⟩ := exists_comparisonInverse T hT (sub_pos.mpr hσμ)
    (show μ - σ ≤ z.re + μ by linarith only [hz])
  have hclose := (norm_preconditioned_schur_le j H A T B C Y z E V hE hV hR hK hC hY ht hr ha).trans_lt hstrict
  obtain ⟨S, hS⟩ := exists_equiv_of_preconditioned_close _ V hclose
  obtain ⟨U, hU, _⟩ := blockEquiv_of_schur j H A B C z E S hE hS
  exact ⟨U, hU⟩

section CoerciveComplement

variable {D' Q' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D'] [CompleteSpace D']
  [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q'] [CompleteSpace Q']

/-- A physical form bound and strong solvability supply the complement inverse used by the
response theorem. Surjectivity can be established separately by weak solvability and regularity. -/
theorem halfPlane_block_resolvent_of_surjective_complement
    [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (j H : D' →L[ℂ] Q') (A T : M →L[ℂ] M) (B : M →L[ℂ] Q') (C : Q' →L[ℂ] M)
    (Y : M →L[ℂ] D') {c μ σ returnCap responseCap t r a : ℝ}
    (hσc : σ < c) (hσμ : σ < μ) (hj : Function.Injective j)
    (hH : ∀ x, (inner ℂ (j x) (H x)).re ≤ -c * ‖j x‖ ^ 2)
    (hT : ∀ x, (inner ℂ x (T x)).re ≤ -μ * ‖x‖ ^ 2)
    (hQ : ∀ z : ℂ, -σ ≤ z.re → Function.Surjective (shift j H z))
    (hC : ‖C‖ ≤ returnCap) (hY : ‖j.comp Y‖ ≤ responseCap) (ht : ‖T‖ ≤ t)
    (hr : ‖B + H.comp Y‖ ≤ r) (ha : ‖A + C.comp (j.comp Y) - T‖ ≤ a)
    (hstrict : returnCap * responseCap / (c - σ) * (1 + t / (μ - σ)) +
        (a + returnCap * r / (c - σ)) / (μ - σ) < 1) :
    ∀ z : ℂ, -σ ≤ z.re →
      ∃ U : (M × D') ≃L[ℂ] (M × Q'), U.toContinuousLinearMap = blockPencil j H A B C z := by
  refine halfPlane_block_resolvent j H A T B C Y hσc hσμ hT ?_ hC hY ht hr ha hstrict
  intro z hz
  exact exists_complementInverse_of_surjective j H hj hH (sub_pos.mpr hσc)
    (by linarith only [hz]) (hQ z hz)

end CoerciveComplement

end

end Navier.Stokes3Analytic.FiniteWaveResponse
