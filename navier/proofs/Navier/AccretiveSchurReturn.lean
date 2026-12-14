import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.FieldSimp
import Navier.SourceAwareSchurReturnHypotheses

/-!
# one-sided Schur returns in the strong metric

The real-part floor concerns the full tail. Only the signed center can be
restricted to the observation port. Recovery uses unrestricted forcing.
-/

namespace Navier.AccretiveSchurReturn

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] {γ : ℝ}

/-- The radius is paid after subtracting the center, even for a nonnormal tail. -/
theorem inverse_disk (H : T ≃L[ℝ] T) (hγ : 0 < γ)
    (hf : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ) :
    ‖H.symm.toContinuousLinearMap - (2 * γ)⁻¹ • ContinuousLinearMap.id ℝ T‖ ≤ (2 * γ)⁻¹ := by
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have h := hf (H.symm z)
  rw [H.apply_symm_apply] at h
  change ‖H.symm z - (2 * γ)⁻¹ • z‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hγ.le]

/-- A full-space real-part floor gives an inverse for arbitrary forcing. -/
theorem inverse_of_floor [CompleteSpace T] (K : T →L[ℝ] T) (hγ : 0 < γ)
    (hf : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪K x, x⟫_ℝ) :
    ∃ H : T ≃L[ℝ] T, H.toContinuousLinearMap = K ∧ ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹ := by
  have hform : IsCoercive ((innerSL ℝ).comp K) :=
    ⟨γ, hγ, fun x => by simpa [pow_two, mul_assoc] using hf x⟩
  let H := hform.continuousLinearEquivOfBilin
  have hH : H.toContinuousLinearMap = K := by
    ext x
    exact (hform.unique_continuousLinearEquivOfBilin (v := x) (f := K x) (fun _ => rfl)).symm
  refine ⟨H, hH, ?_⟩
  have hdisk := inverse_disk H hγ (by rw [← hH] at hf; exact hf)
  let I := ContinuousLinearMap.id ℝ T
  have hi : ‖(2 * γ)⁻¹ • I‖ ≤ (2 * γ)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) norm_id_le
  have hm := (norm_sub_norm_le H.symm.toContinuousLinearMap ((2 * γ)⁻¹ • I)).trans hdisk
  rw [show γ⁻¹ = (2 * γ)⁻¹ + (2 * γ)⁻¹ by ring]
  linarith only [hm, hi]

/-- The same argument covers a corrected dual row and its full primal residual. -/
theorem disk_return (H : T ≃L[ℝ] T) (E : S →L[ℝ] S) (P : T →L[ℝ] S) (R : S →L[ℝ] T)
    {σ ρ : ℝ} (hγ : 0 < γ) (hf : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪H x, x⟫_ℝ)
    (hp : ‖P‖ ≤ σ) (hr : ‖R‖ ≤ ρ) :
    ‖E + P.comp (H.symm.toContinuousLinearMap.comp R)‖ ≤
      ‖E + (2 * γ)⁻¹ • P.comp R‖ + σ * ρ / (2 * γ) := by
  let L := H.symm.toContinuousLinearMap - (2 * γ)⁻¹ • ContinuousLinearMap.id ℝ T
  have hl : ‖L.comp R‖ ≤ (2 * γ)⁻¹ * ρ := (opNorm_comp_le _ _).trans
    (mul_le_mul (inverse_disk H hγ hf) hr (norm_nonneg _) (by positivity))
  have he : E + P.comp (H.symm.toContinuousLinearMap.comp R) =
      E + (2 * γ)⁻¹ • P.comp R + P.comp (L.comp R) := by
    ext x
    simp [L]
  rw [he, show σ * ρ / (2 * γ) = σ * ((2 * γ)⁻¹ * ρ) by ring]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((opNorm_comp_le _ _).trans
    (mul_le_mul hp hl (norm_nonneg _) ((norm_nonneg _).trans hp))))

/-- A port can be any map through which the row factors exactly. -/
theorem port_center (E : S →L[ℝ] S) (P : T →L[ℝ] S) (R : S →L[ℝ] T)
    (J : T →L[ℝ] T) {e σ r : ℝ} (hγ : 0 < γ) (hJ : P.comp J = P)
    (he : ‖E‖ ≤ e) (hp : ‖P‖ ≤ σ) (hr : ‖J.comp R‖ ≤ r) :
    ‖E + (2 * γ)⁻¹ • P.comp R‖ ≤ e + σ * r / (2 * γ) := by
  have hn : ‖P.comp R‖ ≤ σ * r := by
    rw [← hJ, comp_assoc]
    exact (opNorm_comp_le _ _).trans (mul_le_mul hp hr (norm_nonneg _) ((norm_nonneg _).trans hp))
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
  exact add_le_add he (mul_le_mul_of_nonneg_left hn (by positivity))

/-- The actual operator, independent of the proposed core inverse and tail extension. -/
structure Blocks (S T : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] where
  D : S →L[ℝ] S
  B : T →L[ℝ] S
  C : S →L[ℝ] T
  H : T →L[ℝ] T

/-- Squared Frobenius comparison for the orthogonal split. -/
def recovery (δ γ a₀ w σ ρ : ℝ) : ℝ :=
  let a := a₀ / (1 - δ)
  let j := σ * γ⁻¹ / (1 - δ)
  let c := w + γ⁻¹ * ρ
  a ^ 2 + j ^ 2 + (c * a) ^ 2 + (γ⁻¹ + c * j) ^ 2

namespace Blocks

variable (L : Blocks S T) (A : S →L[ℝ] S) (W : S →L[ℝ] T)

def residual : S →L[ℝ] T := L.C + L.H.comp W

def center (γ : ℝ) : S →L[ℝ] S :=
  ContinuousLinearMap.id ℝ S - A.comp (L.D + L.B.comp W) +
    (2 * γ)⁻¹ • (A.comp L.B).comp (L.residual W)

def action (z : S × T) : S × T := (L.D z.1 + L.B z.2, L.C z.1 + L.H z.2)

/-- Use the sum of squares explicitly. The default product norm is the maximum. -/
def InverseBound (M₂ : ℝ) : Prop :=
  Function.Bijective L.action ∧ ∀ z, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤
    M₂ * (‖(L.action z).1‖ ^ 2 + ‖(L.action z).2‖ ^ 2)

/-- The same trial must meet the strict Schur target and the inclusive recovery target. -/
def Certified (δ M₂ : ℝ) : Prop :=
  (∃ H : T ≃L[ℝ] T, H.toContinuousLinearMap = L.H ∧
    ‖ContinuousLinearMap.id ℝ S - A.comp (L.D - L.B.comp (H.symm.toContinuousLinearMap.comp L.C))‖ < δ) ∧
  L.InverseBound M₂

private def reduced (H : T ≃L[ℝ] T) := L.D - L.B.comp (H.symm.toContinuousLinearMap.comp L.C)

variable {δ σ ρ a₀ w : ℝ}

/-- No truncation of the solve is implicit in the zero extension of W. -/
theorem defect (H : T ≃L[ℝ] T) (hH : H.toContinuousLinearMap = L.H)
    (hγ : 0 < γ) (hf : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪L.H x, x⟫_ℝ)
    (hp : ‖A.comp L.B‖ ≤ σ) (hr : ‖L.residual W‖ ≤ ρ) :
    ‖ContinuousLinearMap.id ℝ S - A.comp (L.D - L.B.comp (H.symm.toContinuousLinearMap.comp L.C))‖ ≤
      ‖L.center A W γ‖ + σ * ρ / (2 * γ) := by
  let E := ContinuousLinearMap.id ℝ S - A.comp (L.D + L.B.comp W)
  have he : ContinuousLinearMap.id ℝ S - A.comp (L.reduced H) =
      E + (A.comp L.B).comp (H.symm.toContinuousLinearMap.comp (L.residual W)) := by
    ext x
    simp [E, reduced, residual, ← hH]
    abel
  change ‖ContinuousLinearMap.id ℝ S - A.comp (L.reduced H)‖ ≤ _
  rw [he]
  exact disk_return H E _ _ hγ (by rw [← hH] at hf; exact hf) hp hr

private theorem eliminate (H : T ≃L[ℝ] T) (hH : H.toContinuousLinearMap = L.H)
    (z y : S × T) :
    L.action z = y ↔ L.reduced H z.1 = y.1 - L.B (H.symm y.2) ∧
      z.2 = H.symm (y.2 - L.C z.1) := by
  have ht : L.C z.1 + L.H z.2 = y.2 ↔ z.2 = H.symm (y.2 - L.C z.1) := by
    rw [← hH, H.eq_symm_apply, eq_sub_iff_add_eq', ContinuousLinearEquiv.coe_coe]
  rw [Prod.ext_iff]
  change (L.D z.1 + L.B z.2 = y.1 ∧ L.C z.1 + L.H z.2 = y.2) ↔ _
  rw [ht]
  apply and_congr_left
  intro hz
  simp only [hz, reduced, sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
  rw [eq_sub_iff_add_eq]
  abel_nf

private theorem bijective (H : T ≃L[ℝ] T) (hH : H.toContinuousLinearMap = L.H)
    (h : Function.Bijective (L.reduced H)) : Function.Bijective L.action := by
  constructor
  · intro x y he
    obtain ⟨hx, hx'⟩ := (L.eliminate H hH _ _).mp he
    obtain ⟨hy, hy'⟩ := (L.eliminate H hH y _).mp rfl
    have hs := h.1 (hx.trans hy.symm)
    exact Prod.ext hs (by rw [hx', hy', hs])
  · intro y
    obtain ⟨x, hx⟩ := h.2 (y.1 - L.B (H.symm y.2))
    exact ⟨(x, H.symm (y.2 - L.C x)), (L.eliminate H hH _ _).mpr ⟨hx, rfl⟩⟩

private theorem core_bound (H : T ≃L[ℝ] T)
    (hinv : ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹)
    (hd : ‖ContinuousLinearMap.id ℝ S - A.comp (L.reduced H)‖ ≤ δ) (hδ : δ < 1)
    (ha : ‖A‖ ≤ a₀) (hp : ‖A.comp L.B‖ ≤ σ) (z y : S × T)
    (hx : L.reduced H z.1 = y.1 - L.B (H.symm y.2)) :
    ‖z.1‖ ≤ a₀ / (1 - δ) * ‖y.1‖ + σ * γ⁻¹ / (1 - δ) * ‖y.2‖ := by
  let F := ContinuousLinearMap.id ℝ S - A.comp (L.reduced H)
  have hF := (F.le_opNorm z.1).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h1 := (A.le_opNorm y.1).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h2 : ‖A (L.B (H.symm y.2))‖ ≤ σ * (γ⁻¹ * ‖y.2‖) :=
    ((A.comp L.B).le_opNorm _).trans (mul_le_mul hp
      (H.symm.toContinuousLinearMap.le_of_opNorm_le hinv _) (norm_nonneg _) ((norm_nonneg _).trans hp))
  have he : z.1 = F z.1 + (A y.1 - A (L.B (H.symm y.2))) := by simp [F, hx]
  have hz := (norm_add_le _ _).trans (add_le_add hF ((norm_sub_le _ _).trans (add_le_add h1 h2)))
  rw [← he] at hz
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by linarith)]
  linarith only [hz]

private theorem tail_bound (H : T ≃L[ℝ] T) (hH : H.toContinuousLinearMap = L.H)
    (hinv : ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹)
    (hw : ‖W‖ ≤ w) (hr : ‖L.residual W‖ ≤ ρ) (z y : S × T)
    (ht : z.2 = H.symm (y.2 - L.C z.1)) :
    ‖z.2‖ ≤ γ⁻¹ * ‖y.2‖ + (w + γ⁻¹ * ρ) * ‖z.1‖ := by
  let U := W - H.symm.toContinuousLinearMap.comp (L.residual W)
  have hU : ‖U‖ ≤ w + γ⁻¹ * ρ := (norm_sub_le _ _).trans (add_le_add hw
    ((opNorm_comp_le _ _).trans (mul_le_mul hinv hr (norm_nonneg _) ((norm_nonneg _).trans hinv))))
  have he : z.2 = H.symm y.2 + U z.1 := by
    rw [ht]
    simp [U, residual, ← hH]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (H.symm.toContinuousLinearMap.le_of_opNorm_le hinv _) (U.le_of_opNorm_le hU _))

private theorem two_rows {x y f g a j b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h1 : x ≤ a * f + j * g) (h2 : y ≤ b * g + c * x) :
    x ^ 2 + y ^ 2 ≤ (a ^ 2 + j ^ 2 + (c * a) ^ 2 + (b + c * j) ^ 2) * (f ^ 2 + g ^ 2) := by
  have ht := h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hc))
  apply (add_le_add (pow_le_pow_left₀ hx h1 2) (pow_le_pow_left₀ hy ht 2)).trans
  linarith only [sq_nonneg (a * g - j * f), sq_nonneg (c * a * g - (b + c * j) * f)]

/-- The full-space floor supplies surjectivity. The strict disk test handles the finite core.
The arbitrary tail source retains the full inverse coefficient in both rows. -/
theorem recover [CompleteSpace T] [FiniteDimensional ℝ S]
    (hγ : 0 < γ) (hf : ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪L.H x, x⟫_ℝ)
    (ha : ‖A‖ ≤ a₀) (hw : ‖W‖ ≤ w) (hp : ‖A.comp L.B‖ ≤ σ) (hr : ‖L.residual W‖ ≤ ρ)
    (hbudget : ‖L.center A W γ‖ + σ * ρ / (2 * γ) < δ) (hδ : δ < 1)
    {M₂ : ℝ} (hm : recovery δ γ a₀ w σ ρ ≤ M₂) : L.Certified A δ M₂ := by
  obtain ⟨H, hH, hinv⟩ := inverse_of_floor L.H hγ hf
  have hd : ‖ContinuousLinearMap.id ℝ S - A.comp (L.reduced H)‖ < δ :=
    (L.defect A W H hH hγ hf hp hr).trans_lt hbudget
  have hb := SourceAwareSchurReturnHypotheses.core_bijective _ _ (hd.trans hδ)
  refine ⟨⟨H, hH, hd⟩, L.bijective H hH hb, ?_⟩
  intro z
  obtain ⟨hx, ht⟩ := (L.eliminate H hH z _).mp rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
  exact two_rows (norm_nonneg _) (norm_nonneg _)
    (add_nonneg ((norm_nonneg _).trans hw) (mul_nonneg (by positivity) ((norm_nonneg _).trans hr)))
    (L.core_bound A H hinv hd.le hδ ha hp _ _ hx) (L.tail_bound W H hH hinv hw hr _ _ ht)

/-- Direct 30-bit replay. Exact finite map caps and the infinite floor remain premises. -/
theorem cyclic_direct [CompleteSpace T] [FiniteDimensional ℝ S]
    (J : T →L[ℝ] T) (hJ : (A.comp L.B).comp J = A.comp L.B)
    (hf : ∀ x, 49 / 100 * ‖x‖ ^ 2 ≤ ⟪L.H x, x⟫_ℝ)
    (ha : ‖A‖ ≤ 1554081204808208 / 2 ^ 48)
    (hw : ‖W‖ ≤ 269067489272877 / 2 ^ 48)
    (hp : ‖A.comp L.B‖ ≤ 324043256577475 / 2 ^ 48)
    (hr : ‖L.residual W‖ ≤ 26963717558196 / 2 ^ 48)
    (hj : ‖J.comp (L.residual W)‖ ≤ 49060707 / 2 ^ 48)
    (he : ‖ContinuousLinearMap.id ℝ S - A.comp (L.D + L.B.comp W)‖ ≤ 93374743 / 2 ^ 48) :
    L.Certified A (112533 / 1000000) (122925 / 1000) := by
  refine L.recover A W (by norm_num) hf ha hw hp hr ?_ (by norm_num) (by norm_num [recovery])
  have hc := port_center _ _ _ _ (by norm_num : (0 : ℝ) < 49 / 100) hJ he hp hj
  exact (add_le_add hc le_rfl).trans_lt (by norm_num)

end Blocks
end
end Navier.AccretiveSchurReturn

/-- info: 'Navier.AccretiveSchurReturn.Blocks.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.AccretiveSchurReturn.Blocks.recover


/-- info: 'Navier.AccretiveSchurReturn.Blocks.cyclic_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.AccretiveSchurReturn.Blocks.cyclic_direct
