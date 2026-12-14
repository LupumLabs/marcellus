import Mhd.Frontiers.RankOneKypLowerCertificates
import Mhd.Frontiers.RankOneKypRecoveryBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/-! Joint variation of the full terminal pencils in scaled rotation coordinates. -/

namespace Mhd.RankOneKypJointVariation

open Matrix RankOneKypTraceGap RankOneKypPerspective RankOneKypRecoveryBounds
open Filter Set
open scoped Topology

noncomputable section

/-- A perturbation in centered storage, both scaled rotations, frequency, and ratio. -/
structure Direction where
  Q : Mat4
  A : ℝ
  B : ℝ
  W : ℝ
  ρ : ℝ

/-- With `A = Wa` and `B = Wb`, the unit coupling is scaled by `W`. -/
def scaledSkew (A B W : ℝ) : Mat4 :=
  !![0, A, -W, 0; -A, 0, 0, 0; W, 0, 0, B; 0, 0, -B, 0]

def commutator (Q S : Mat4) : Mat4 := Q * S - S * Q

def scaledPencil (Q : Mat4) (A B W r : ℝ) : Mat4 :=
  J0 + (2 * r) • commutator Q (scaledSkew A B W) -
    (15 / 4 : ℝ) • (Q * lowerProjector * Qᵀ)

def centered (p : RankOneKypLowerCertificates.ReducedPoint) : Mat4 :=
  RankOneKypLowerCertificates.storage p - (6 / 5 : ℝ) • 1

theorem centered_eq (p : RankOneKypLowerCertificates.ReducedPoint) :
    centered p = !![0, p.x, p.z, 0; p.x, 0, 0, p.w; p.z, 0, 0, p.y; 0, p.w, p.y, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centered, RankOneKypLowerCertificates.storage, Matrix.sub_apply, Matrix.smul_apply,
      one_apply, cons_val_two, cons_val_three]

theorem centered_symm (p : RankOneKypLowerCertificates.ReducedPoint) : (centered p).IsSymm := by
  rw [centered_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The linear term common to both endpoint pencils at collision. -/
def lowerVariation (Q : Mat4) (A B W : ℝ) (d : Direction) : Mat4 :=
  (2 : ℝ) • (commutator d.Q (scaledSkew A B W) + commutator Q (scaledSkew d.A d.B d.W)) -
    (15 / 4 : ℝ) • (d.Q * lowerProjector * Qᵀ + Q * lowerProjector * d.Qᵀ)

def ratioVariation (Q : Mat4) (A B W : ℝ) : Mat4 :=
  (2 : ℝ) • commutator Q (scaledSkew A B W)

def upperVariation (Q : Mat4) (A B W : ℝ) (d : Direction) : Mat4 :=
  lowerVariation Q A B W d + d.ρ • ratioVariation Q A B W

/-- Divide the physical cost derivative at collision by the positive factor `128 W`. -/
def normalizedCostVariation (W : ℝ) (d : Direction) : ℝ :=
  d.W - (3 / 4) * W * d.ρ

theorem pencil_eq_scaled (U : Mat4) {W : ℝ} (hW : W ≠ 0) (A B r : ℝ) :
    pencil U (A / W) (B / W) (r * W) (4 / 3) =
      scaledPencil (U - (6 / 5 : ℝ) • 1) A B W r := by
  have hS : W • skew (A / W) (B / W) = scaledSkew A B W := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [skew, scaledSkew, Matrix.smul_apply, smul_eq_mul, cons_val_two, cons_val_three] <;>
      field_simp
  rw [pencil_terminal_eq]
  simp only [scaledPencil, terminalPenalty, drift, commutator, ← hS,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  module

private theorem hasDerivAt_matrix_mul {f g : ℝ → Mat4} {f' g' : Mat4}
    (hf : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun s => g s i j) (g' i j) 0) (i j : Fin 4) :
    HasDerivAt (fun s => (f s * g s) i j) ((f' * g 0 + f 0 * g') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  convert (HasDerivAt.sum (u := Finset.univ) fun k _ => (hf i k).mul (hg k j)) using 1
  all_goals try rfl

private theorem hasDerivAt_affine (a v : ℝ) :
    HasDerivAt (fun s => a + s * v) v 0 :=
  (hasDerivAt_mul_const v).const_add a

private theorem hasDerivAt_scaledPencil (Q : Mat4) (A B W : ℝ) (d : Direction) (dr : ℝ)
    (i j : Fin 4) :
    HasDerivAt (fun s => scaledPencil (Q + s • d.Q)
      (A + s * d.A) (B + s * d.B) (W + s * d.W) (1 + s * dr) i j)
      ((lowerVariation Q A B W d + dr • ratioVariation Q A B W) i j) 0 := by
  let q := fun s : ℝ => Q + s • d.Q
  let k := fun s : ℝ => scaledSkew (A + s * d.A) (B + s * d.B) (W + s * d.W)
  let k' := scaledSkew d.A d.B d.W
  have hq : ∀ i j, HasDerivAt (fun s => q s i j) (d.Q i j) 0 := fun i j =>
    hasDerivAt_affine (Q i j) (d.Q i j)
  have hk : ∀ i j, HasDerivAt (fun s => k s i j) (k' i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [k, k', scaledSkew, cons_val_two, cons_val_three] <;>
      first
      | exact hasDerivAt_const 0 0
      | exact hasDerivAt_affine _ _
      | exact hasDerivAt_mul_const _
      | simp only [← mul_neg]; exact hasDerivAt_mul_const _
  have hp : ∀ i j, HasDerivAt (fun _ : ℝ => lowerProjector i j) ((0 : Mat4) i j) 0 :=
    fun i j => hasDerivAt_const 0 _
  have hpen := hasDerivAt_matrix_mul (g := fun s => (q s)ᵀ) (g' := d.Qᵀ)
    (hasDerivAt_matrix_mul hq hp) (fun i j => hq j i) i j
  have hcomm := (hasDerivAt_matrix_mul hq hk i j).sub (hasDerivAt_matrix_mul hk hq i j)
  have hdr := ((hasDerivAt_affine 1 dr).const_mul 2).mul hcomm
  have h := (hdr.const_add (J0 i j)).sub (hpen.const_mul (15 / 4))
  convert h using 1
  all_goals try rfl
  simp [q, k, k', commutator, lowerVariation, ratioVariation, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Pi.sub_apply]
  ring

def terminalAlong (Q : Mat4) (A B W : ℝ) (d : Direction) (dr s : ℝ) : Mat4 :=
  let Ws := W + s * d.W
  pencil (((6 / 5 : ℝ) • 1 + Q) + s • d.Q) ((A + s * d.A) / Ws)
    ((B + s * d.B) / Ws) ((1 + s * dr) * Ws) (4 / 3)

/-- Derivatives of the original terminal pencils along affine perturbations in
scaled rotation coordinates. Use ratio slope zero for the lower endpoint. -/
theorem hasDerivAt_terminal (Q : Mat4) (A B : ℝ) {W : ℝ} (hW : W ≠ 0)
    (d : Direction) (dr : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s => terminalAlong Q A B W d dr s i j)
      ((lowerVariation Q A B W d + dr • ratioVariation Q A B W) i j) 0 := by
  apply (hasDerivAt_scaledPencil Q A B W d dr i j).congr_of_eventuallyEq
  have hne : ∀ᶠ s in nhds (0 : ℝ), W + s * d.W ≠ 0 := by
    apply (show ContinuousAt (fun s : ℝ => W + s * d.W) 0 by fun_prop).eventually_ne
    simpa using hW
  filter_upwards [hne] with s hs
  dsimp only [terminalAlong]
  have hU : (6 / 5 : ℝ) • 1 + Q + s • d.Q - (6 / 5 : ℝ) • 1 = Q + s • d.Q := by abel
  rw [pencil_eq_scaled _ hs, hU]

theorem hasDerivAt_cost (W : ℝ) (d : Direction) :
    HasDerivAt (fun s =>
      32 * (W + s * d.W) ^ 2 * (1 + s * d.ρ) * (7 - 5 * (1 + s * d.ρ)))
      (128 * W * normalizedCostVariation W d) 0 := by
  have hW := (hasDerivAt_affine W d.W).pow 2
  have hρ := hasDerivAt_affine 1 d.ρ
  have hf := (hasDerivAt_const (0 : ℝ) (7 : ℝ)).sub (hρ.const_mul 5)
  have h := ((hW.const_mul 32).mul hρ).mul hf
  convert h using 1
  all_goals try rfl
  simp [normalizedCostVariation, Pi.mul_apply, Pi.sub_apply]
  ring

/-- At the zero face, right derivatives of feasible curves lie in the PSD cone. -/
theorem posSemidef_of_right_derivative {F : ℝ → Mat4} {D : Mat4} (hz : F 0 = 0)
    (hd : ∀ i j, HasDerivAt (fun s => F s i j) (D i j) 0)
    (hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), (F s).PosSemidef) : D.PosSemidef := by
  have he (i j : Fin 4) : Tendsto (fun s : ℝ => (s⁻¹ • F s) i j) (𝓝[>] 0) (𝓝 (D i j)) := by
    simpa [hz, Matrix.smul_apply, smul_eq_mul] using (hd i j).tendsto_slope_zero_right
  have hpsd : ∀ᶠ s : ℝ in 𝓝[>] 0, (s⁻¹ • F s).PosSemidef := by
    filter_upwards [hf, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hs hpos
    exact hs.smul (inv_nonneg.mpr hpos.le)
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    ext i j
    apply tendsto_nhds_unique_of_eventuallyEq (he j i) (he i j)
    filter_upwards [hpsd] with s hs using (isHermitian_iff_isSymm.mp hs.isHermitian).apply i j
  · intro v
    have ht : Tendsto (fun s : ℝ => s⁻¹ • F s) (𝓝[>] 0) (𝓝 D) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (he i)
    have hc : Continuous (fun M : Mat4 => star v ⬝ᵥ (M *ᵥ v)) := by
      unfold dotProduct mulVec
      fun_prop
    apply isClosed_Ici.mem_of_tendsto (hc.continuousAt.tendsto.comp ht)
    filter_upwards [hpsd] with s hs using hs.dotProduct_mulVec_nonneg v

end
end Mhd.RankOneKypJointVariation
