import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceCertificate
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-! Signatures of chain forms read from continuants.

Additivity: the product of two forms on finite-dimensional real spaces has the sum of their
`sigPos`, `sigNeg` and radical dimensions (`sig_prod`). Three elimination steps follow on
`ℝ × N`: a nonzero pivot `d t² + 2 t ℓ y + R y` (`sig_pivot`), a zero pivot with a nonzero
coupling `2 e t s + a s² + 2 s ℓ y + R y` (`sig_pairPivot`), and a free coordinate `R y`
(`sig_freeCoordinate`).

A chain of length `r` with diagonal `a`, off-diagonal `e` and its last coordinate attached to a
linear functional `β` on a space `W` carrying a form `R` has the value
`chainValue r a e x + 2 x_(r-1) β w + R w`. Its continuants are `cont a e 0 = 1`,
`cont a e 1 = a 0` and `cont a e (k+2) = a (k+1) cont a e (k+1) - e k² cont a e k`. If every
`e i` with `i + 1 < r` is nonzero and either `cont a e r ≠ 0` or `β = 0`, then `sigNeg` is the
number of sign changes of `cont a e 0, ..., cont a e r` after deleting zeros plus `sigNeg` of
`R - (cont a e (r-1) / cont a e r) β²`, the radical gains one dimension exactly when
`cont a e r = 0`, and `sigPos` takes the rest (`chain_signature`). Zero continuants need no
separate hypothesis: an interior zero is crossed by the pair pivot, and a final zero is the
radical. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix QuadraticMap Module

/-! ### Additivity over products -/

section Product

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [FiniteDimensional ℝ M₁]
  [AddCommGroup M₂] [Module ℝ M₂] [FiniteDimensional ℝ M₂]

private theorem le_sigPos_prod (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigPos Q₁ + sigPos Q₂ ≤ sigPos (Q₁.prod Q₂) := by
  obtain ⟨V₁, h₁, p₁⟩ := exists_finrank_eq_sigPos_and_posDef Q₁
  obtain ⟨V₂, h₂, p₂⟩ := exists_finrank_eq_sigPos_and_posDef Q₂
  let f : V₁ × V₂ →ₗ[ℝ] M₁ × M₂ := V₁.subtype.prodMap V₂.subtype
  have hinj : Function.Injective f := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← h₁, ← h₂, ← Module.finrank_prod, ← LinearMap.finrank_range_of_inj hinj]
  refine le_sigPos_of_posDef _ fun x hx => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := LinearMap.mem_range.mp x.2
  have hx' : (x : M₁ × M₂) = ((a : M₁), (b : M₂)) := hab.symm
  rw [QuadraticMap.restrict_apply, hx', QuadraticMap.prod_apply]
  have ha : 0 ≤ Q₁ a := by
    by_cases h0 : a = 0
    · simp [h0]
    · exact (p₁ a h0).le
  have hb : 0 ≤ Q₂ b := by
    by_cases h0 : b = 0
    · simp [h0]
    · exact (p₂ b h0).le
  by_cases h0 : a = 0
  · have hb0 : b ≠ 0 := fun hb0 => hx (Subtype.ext (by rw [hx', h0, hb0]; rfl))
    have := p₂ b hb0
    rw [QuadraticMap.restrict_apply] at this
    linarith
  · have := p₁ a h0
    rw [QuadraticMap.restrict_apply] at this
    linarith

private theorem le_radical_prod (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    finrank ℝ Q₁.radical + finrank ℝ Q₂.radical ≤ finrank ℝ (Q₁.prod Q₂).radical := by
  let f : Q₁.radical × Q₂.radical →ₗ[ℝ] M₁ × M₂ := Q₁.radical.subtype.prodMap Q₂.radical.subtype
  have hinj : Function.Injective f := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← Module.finrank_prod, ← LinearMap.finrank_range_of_inj hinj]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have ha := QuadraticMap.mem_radical_iff'.mp a.2
  have hb := QuadraticMap.mem_radical_iff'.mp b.2
  rw [QuadraticMap.mem_radical_iff']
  refine ⟨by simp [f, ha.1, hb.1], fun y => ?_⟩
  simp only [f, LinearMap.prodMap_apply, Submodule.subtype_apply, Prod.fst_add, Prod.snd_add,
    QuadraticMap.prod_apply]
  rw [ha.2, hb.2]

/-- Signatures add over products: `sigPos`, `sigNeg` and the radical dimension of `Q₁.prod Q₂`
are the sums of those of `Q₁` and `Q₂`. -/
theorem sig_prod (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ ∧
      sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ ∧
      finrank ℝ (Q₁.prod Q₂).radical = finrank ℝ Q₁.radical + finrank ℝ Q₂.radical := by
  have hneg : -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
    ext x
    simp only [QuadraticMap.neg_apply, QuadraticMap.prod_apply]
    ring
  have hp := le_sigPos_prod Q₁ Q₂
  have hn := le_sigPos_prod (-Q₁) (-Q₂)
  rw [← hneg, sigPos_neg, sigPos_neg, sigPos_neg] at hn
  have hr := le_radical_prod Q₁ Q₂
  have t₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₁)
  have t₂ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₂)
  have t := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₁.prod Q₂)
  rw [Module.finrank_prod] at t
  refine ⟨?_, ?_, ?_⟩ <;> omega

omit [FiniteDimensional ℝ M₁] [FiniteDimensional ℝ M₂] in
/-- Equivalent forms have the same `sigPos`, `sigNeg` and radical dimension. -/
theorem sig_equivalent {Q₁ : QuadraticForm ℝ M₁} {Q₂ : QuadraticForm ℝ M₂}
    (h : QuadraticMap.Equivalent Q₁ Q₂) :
    sigPos Q₁ = sigPos Q₂ ∧ sigNeg Q₁ = sigNeg Q₂ ∧
      finrank ℝ Q₁.radical = finrank ℝ Q₂.radical :=
  ⟨h.sigPos_eq, h.sigNeg_eq, h.rank_radical_eq⟩

end Product

/-! ### Forms on the line and the plane -/

/-- `t ↦ d t²` on `ℝ`. -/
def lineForm (d : ℝ) : QuadraticForm ℝ ℝ := d • QuadraticMap.sq

theorem lineForm_apply (d t : ℝ) : lineForm d t = d * t ^ 2 := by
  simp [lineForm, pow_two]

/-- `t ↦ d t²` has `sigPos = [0 < d]`, `sigNeg = [d < 0]` and radical dimension `[d = 0]`. -/
theorem sig_lineForm (d : ℝ) :
    sigPos (lineForm d) = (if 0 < d then 1 else 0) ∧
      sigNeg (lineForm d) = (if d < 0 then 1 else 0) ∧
      finrank ℝ (lineForm d).radical = (if d = 0 then 1 else 0) := by
  classical
  have hequiv : QuadraticMap.Equivalent (lineForm d)
      (weightedSumSquares ℝ fun _ : Fin 1 => d) := by
    refine ⟨⟨(LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm, fun t => ?_⟩⟩
    simp [weightedSumSquares_apply, lineForm_apply, pow_two]
  have hc : ∀ P : Prop, [Decidable P] → ({_i : Fin 1 | P}.ncard = if P then 1 else 0) := by
    intro P _
    by_cases hP : P <;> simp [hP]
  refine ⟨?_, ?_, ?_⟩
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv, hc]
  · rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv, hc]
  · rw [hequiv.rank_radical_eq, QuadraticForm.radical_weightedSumSquares, Pi.dim_spanSubset, hc]

/-- `(t, s) ↦ 2 e t s` on `ℝ × ℝ`. -/
def planeForm (e : ℝ) : QuadraticForm ℝ (ℝ × ℝ) :=
  (2 * e) • QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

theorem planeForm_apply (e t s : ℝ) : planeForm e (t, s) = 2 * e * t * s := by
  simp [planeForm, linMulLin_apply]
  ring

/-- For `e ≠ 0`, `(t, s) ↦ 2 e t s` has one positive and one negative direction and no radical. -/
theorem sig_planeForm {e : ℝ} (he : e ≠ 0) :
    sigPos (planeForm e) = 1 ∧ sigNeg (planeForm e) = 1 ∧ finrank ℝ (planeForm e).radical = 0 := by
  classical
  let f : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofLinear
    (LinearMap.pi fun i => if i = 0 then LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
      else LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)
    ((2⁻¹ : ℝ) • (((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj 1).prod
      ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj 1)))
    (by
      ext v i
      fin_cases i <;> simp <;> ring)
    (by
      ext <;> simp <;> ring)
  have hequiv : QuadraticMap.Equivalent (planeForm e)
      (weightedSumSquares ℝ ![e / 2, -(e / 2)]) := by
    refine ⟨⟨f, fun x => ?_⟩⟩
    obtain ⟨t, s⟩ := x
    simp [f, weightedSumSquares_apply, Fin.sum_univ_two, planeForm_apply]
    ring
  have hcard : ∀ P : Fin 2 → Prop, [DecidablePred P] →
      ({i | P i}.ncard = (if P 0 then 1 else 0) + (if P 1 then 1 else 0)) := by
    intro P _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv, hcard]
    rcases lt_or_gt_of_ne he with h | h
    · simp [show ¬ (0 : ℝ) < e / 2 by linarith, show (0 : ℝ) < -(e / 2) by linarith]
    · simp [show (0 : ℝ) < e / 2 by linarith, show ¬ (0 : ℝ) < -(e / 2) by linarith]
  · rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv, hcard]
    rcases lt_or_gt_of_ne he with h | h
    · simp [show e / 2 < 0 by linarith, show ¬ -(e / 2) < 0 by linarith]
    · simp [show ¬ e / 2 < 0 by linarith, show -(e / 2) < 0 by linarith]
  · rw [hequiv.rank_radical_eq, QuadraticForm.radical_weightedSumSquares, Pi.dim_spanSubset, hcard]
    simp [he]

/-! ### Elimination steps -/

section Steps

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

omit [FiniteDimensional ℝ N] in
/-- A nonzero pivot. If `Q (t, y) = d t² + 2 t ℓ y + R y` with `d ≠ 0`, then `Q` is equivalent to
the product of `t ↦ d t²` and `R - d⁻¹ ℓ²`. -/
theorem equivalent_pivot {Q : QuadraticForm ℝ (ℝ × N)} {d : ℝ} (hd : d ≠ 0) (ℓ : N →ₗ[ℝ] ℝ)
    (R : QuadraticForm ℝ N) (hQ : ∀ t y, Q (t, y) = d * t ^ 2 + 2 * t * ℓ y + R y) :
    QuadraticMap.Equivalent Q ((lineForm d).prod (R - d⁻¹ • linMulLin ℓ ℓ)) := by
  let f : (ℝ × N) ≃ₗ[ℝ] (ℝ × N) := LinearEquiv.ofLinear
    ((LinearMap.fst ℝ ℝ N + d⁻¹ • ℓ ∘ₗ LinearMap.snd ℝ ℝ N).prod (LinearMap.snd ℝ ℝ N))
    ((LinearMap.fst ℝ ℝ N - d⁻¹ • ℓ ∘ₗ LinearMap.snd ℝ ℝ N).prod (LinearMap.snd ℝ ℝ N))
    (by ext <;> simp) (by ext <;> simp)
  refine ⟨⟨f, fun x => ?_⟩⟩
  obtain ⟨t, y⟩ := x
  change ((lineForm d).prod (R - d⁻¹ • linMulLin ℓ ℓ)) (f (t, y)) = Q (t, y)
  rw [show f (t, y) = (t + d⁻¹ * ℓ y, y) by simp [f]]
  simp only [QuadraticMap.prod_apply, lineForm_apply, QuadraticMap.sub_apply,
    QuadraticMap.smul_apply, linMulLin_apply, smul_eq_mul, hQ]
  field_simp
  ring

/-- Signature through a nonzero pivot. -/
theorem sig_pivot {Q : QuadraticForm ℝ (ℝ × N)} {d : ℝ} (hd : d ≠ 0) (ℓ : N →ₗ[ℝ] ℝ)
    (R : QuadraticForm ℝ N) (hQ : ∀ t y, Q (t, y) = d * t ^ 2 + 2 * t * ℓ y + R y) :
    sigPos Q = (if 0 < d then 1 else 0) + sigPos (R - d⁻¹ • linMulLin ℓ ℓ) ∧
      sigNeg Q = (if d < 0 then 1 else 0) + sigNeg (R - d⁻¹ • linMulLin ℓ ℓ) ∧
      finrank ℝ Q.radical = finrank ℝ (R - d⁻¹ • linMulLin ℓ ℓ).radical := by
  obtain ⟨hp, hn, hr⟩ := sig_equivalent (equivalent_pivot hd ℓ R hQ)
  obtain ⟨p, q, z⟩ := sig_prod (lineForm d) (R - d⁻¹ • linMulLin ℓ ℓ)
  obtain ⟨lp, ln, lz⟩ := sig_lineForm d
  refine ⟨by rw [hp, p, lp], by rw [hn, q, ln], by rw [hr, z, lz, if_neg hd, zero_add]⟩

/-- A zero pivot with a nonzero coupling. If `Q (t, (s, y)) = 2 e t s + a s² + 2 s ℓ y + R y` with
`e ≠ 0`, then `Q` has one more positive and one more negative direction than `R` and the same
radical dimension. -/
theorem sig_pairPivot {Q : QuadraticForm ℝ (ℝ × (ℝ × N))} {e : ℝ} (he : e ≠ 0) (a : ℝ)
    (ℓ : N →ₗ[ℝ] ℝ) (R : QuadraticForm ℝ N)
    (hQ : ∀ t s y, Q (t, (s, y)) = 2 * e * t * s + a * s ^ 2 + 2 * s * ℓ y + R y) :
    sigPos Q = 1 + sigPos R ∧ sigNeg Q = 1 + sigNeg R ∧
      finrank ℝ Q.radical = finrank ℝ R.radical := by
  let g : (ℝ × (ℝ × N)) →ₗ[ℝ] ((ℝ × ℝ) × N) :=
    ((LinearMap.fst ℝ ℝ (ℝ × N) + ((2 * e)⁻¹ * a) • (LinearMap.fst ℝ ℝ N ∘ₗ LinearMap.snd ℝ ℝ _) +
        e⁻¹ • (ℓ ∘ₗ LinearMap.snd ℝ ℝ N ∘ₗ LinearMap.snd ℝ ℝ _)).prod
      (LinearMap.fst ℝ ℝ N ∘ₗ LinearMap.snd ℝ ℝ _)).prod
      (LinearMap.snd ℝ ℝ N ∘ₗ LinearMap.snd ℝ ℝ _)
  let g' : ((ℝ × ℝ) × N) →ₗ[ℝ] (ℝ × (ℝ × N)) :=
    (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) N -
        ((2 * e)⁻¹ * a) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) N) -
        e⁻¹ • (ℓ ∘ₗ LinearMap.snd ℝ (ℝ × ℝ) N)).prod
      ((LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) N).prod (LinearMap.snd ℝ (ℝ × ℝ) N))
  let f : (ℝ × (ℝ × N)) ≃ₗ[ℝ] ((ℝ × ℝ) × N) := LinearEquiv.ofLinear g g'
    (by ext <;> simp [g, g']) (by ext <;> simp [g, g'])
  have hequiv : QuadraticMap.Equivalent Q ((planeForm e).prod R) := by
    refine ⟨⟨f, fun x => ?_⟩⟩
    obtain ⟨t, s, y⟩ := x
    change ((planeForm e).prod R) (f (t, (s, y))) = Q (t, (s, y))
    rw [show f (t, (s, y)) = ((t + (2 * e)⁻¹ * a * s + e⁻¹ * ℓ y, s), y) by simp [f, g]]
    simp only [QuadraticMap.prod_apply, planeForm_apply, hQ]
    field_simp
  obtain ⟨hp, hn, hr⟩ := sig_equivalent hequiv
  obtain ⟨p, q, z⟩ := sig_prod (planeForm e) R
  obtain ⟨lp, ln, lz⟩ := sig_planeForm he
  exact ⟨by rw [hp, p, lp], by rw [hn, q, ln], by rw [hr, z, lz, zero_add]⟩

/-- A free coordinate. If `Q (t, y) = R y`, then `Q` has the signature of `R` and one more radical
dimension. -/
theorem sig_freeCoordinate {Q : QuadraticForm ℝ (ℝ × N)} (R : QuadraticForm ℝ N)
    (hQ : ∀ t y, Q (t, y) = R y) :
    sigPos Q = sigPos R ∧ sigNeg Q = sigNeg R ∧ finrank ℝ Q.radical = 1 + finrank ℝ R.radical := by
  have hQ' : Q = (lineForm 0).prod R := by
    ext ⟨t, y⟩
    simp [hQ, lineForm_apply]
  obtain ⟨p, q, z⟩ := sig_prod (lineForm 0) R
  obtain ⟨lp, ln, lz⟩ := sig_lineForm 0
  rw [hQ']
  refine ⟨by rw [p, lp]; simp, by rw [q, ln]; simp, by rw [z, lz]; simp⟩

/-- A form on `(Fin 0 → ℝ) × N` that only reads `N` has the signature of its `N` part. -/
theorem sig_emptyFactor {Q : QuadraticForm ℝ ((Fin 0 → ℝ) × N)} (R : QuadraticForm ℝ N)
    (hQ : ∀ x y, Q (x, y) = R y) :
    sigPos Q = sigPos R ∧ sigNeg Q = sigNeg R ∧ finrank ℝ Q.radical = finrank ℝ R.radical := by
  have hQ' : Q = (0 : QuadraticForm ℝ (Fin 0 → ℝ)).prod R := by
    ext ⟨x, y⟩
    simp [hQ]
  have e1 : sigPos (0 : QuadraticForm ℝ (Fin 0 → ℝ)) = 0 :=
    Nat.le_zero.mp (by simpa using sigPos_le_finrank (0 : QuadraticForm ℝ (Fin 0 → ℝ)))
  have e2 : sigNeg (0 : QuadraticForm ℝ (Fin 0 → ℝ)) = 0 := by
    have h := sigPos_le_finrank (-(0 : QuadraticForm ℝ (Fin 0 → ℝ)))
    rw [sigPos_neg] at h
    simpa using h
  have e3 : finrank ℝ (0 : QuadraticForm ℝ (Fin 0 → ℝ)).radical = 0 :=
    Nat.le_zero.mp (by simpa using Submodule.finrank_le (0 : QuadraticForm ℝ (Fin 0 → ℝ)).radical)
  obtain ⟨p, q, z⟩ := sig_prod (0 : QuadraticForm ℝ (Fin 0 → ℝ)) R
  rw [hQ', p, q, z, e1, e2, e3]
  simp

end Steps

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
