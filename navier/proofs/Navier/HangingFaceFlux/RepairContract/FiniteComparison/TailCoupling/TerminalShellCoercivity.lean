import Mathlib.Analysis.InnerProductSpace.PiL2
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.FiveCell

/-! Separation between a shell floor and a spectral ceiling for the same
orthogonal projection controls the whole shell observation. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TerminalShellCoercivity

noncomputable section

open Submodule DegreeEdgeTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cosine of the separation between the two endpoint projection angles. -/
def angleConstant (γ θ : ℝ) : ℝ :=
  Real.sqrt γ * Real.sqrt θ + Real.sqrt (1 - γ) * Real.sqrt (1 - θ)

/-- Sine of the same angle; its square is the strict gap from one. -/
def angleGap (γ θ : ℝ) : ℝ :=
  Real.sqrt (1 - γ) * Real.sqrt θ - Real.sqrt γ * Real.sqrt (1 - θ)

theorem angleIdentity {γ θ : ℝ} (hg : 0 ≤ γ) (hgt : γ ≤ θ) (ht : θ ≤ 1) :
    angleConstant γ θ ^ 2 + angleGap γ θ ^ 2 = 1 := by
  unfold angleConstant angleGap
  calc
    _ = ((Real.sqrt γ)^2 + (Real.sqrt (1 - γ))^2) *
        ((Real.sqrt θ)^2 + (Real.sqrt (1 - θ))^2) := by ring
    _ = 1 := by rw [Real.sq_sqrt hg, Real.sq_sqrt (by linarith : 0 ≤ 1-γ),
      Real.sq_sqrt (hg.trans hgt), Real.sq_sqrt (by linarith : 0 ≤ 1-θ)]; ring

theorem angleGap_pos {γ θ : ℝ} (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1) :
    0 < angleGap γ θ := by
  unfold angleGap
  apply sub_pos.mpr
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hg, Real.sq_sqrt (by linarith : 0 ≤ 1-γ),
    Real.sq_sqrt (hg.trans hgt.le), Real.sq_sqrt (by linarith : 0 ≤ 1-θ)]
  linarith

theorem angleConstant_lt_one {γ θ : ℝ} (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1) :
    angleConstant γ θ < 1 := by
  nlinarith only [angleIdentity hg hgt.le ht, sq_pos_of_pos (angleGap_pos hg hgt ht),
    sq_nonneg (angleConstant γ θ - 1)]

private theorem split_inner (D : Submodule ℝ H) [D.HasOrthogonalProjection] (v s : H) :
    inner ℝ v s = inner ℝ (D.starProjection v) (D.starProjection s) +
      inner ℝ (Dᗮ.starProjection v) (Dᗮ.starProjection s) := by
  rw [D.inner_starProjection_left_eq_right, Dᗮ.inner_starProjection_left_eq_right,
    D.starProjection_eq_self_iff.mpr (D.starProjection_apply_mem s),
    Dᗮ.starProjection_eq_self_iff.mpr (Dᗮ.starProjection_apply_mem s),
    ← inner_add_right, D.starProjection_add_starProjection_orthogonal]

/-- Exact angle estimate for arbitrary, possibly zero, physical vectors. -/
theorem inner_le_angle (D : Submodule ℝ H) [D.HasOrthogonalProjection] {γ θ : ℝ}
    (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1) (v s : H)
    (upper : ‖D.starProjection v‖ ^ 2 ≤ γ * ‖v‖ ^ 2)
    (lower : θ * ‖s‖ ^ 2 ≤ ‖D.starProjection s‖ ^ 2) :
    |inner ℝ v s| ≤ angleConstant γ θ * ‖v‖ * ‖s‖ := by
  let a := ‖D.starProjection v‖
  let b := ‖Dᗮ.starProjection v‖
  let x := ‖D.starProjection s‖
  let y := ‖Dᗮ.starProjection s‖
  have hv : ‖v‖ ^ 2 = a^2 + b^2 := D.norm_sq_eq_add_norm_sq_starProjection v
  have hs : ‖s‖ ^ 2 = x^2 + y^2 := D.norm_sq_eq_add_norm_sq_starProjection s
  change a^2 ≤ γ * ‖v‖^2 at upper
  change θ * ‖s‖^2 ≤ x^2 at lower
  have ha : a ≤ Real.sqrt γ * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hg]
  have hb : Real.sqrt (1 - γ) * ‖v‖ ≤ b := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1-γ)]
    nlinarith only [hv, upper]
  have hx : Real.sqrt θ * ‖s‖ ≤ x := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt (hg.trans hgt.le)]
  have hy : y ≤ Real.sqrt (1 - θ) * ‖s‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1-θ)]
    nlinarith only [hs, lower]
  have sep : angleGap γ θ * (‖v‖ * ‖s‖) ≤ b*x - a*y := by
    have hbx := mul_le_mul hb hx (by positivity) (norm_nonneg _)
    have hay := mul_le_mul ha hy (norm_nonneg _) (by positivity)
    unfold angleGap
    nlinarith only [hbx, hay]
  have sqsep := pow_le_pow_left₀ (mul_nonneg (angleGap_pos hg hgt ht).le
    (mul_nonneg (norm_nonneg v) (norm_nonneg s))) sep 2
  have pyth : (a*x + b*y)^2 + (b*x - a*y)^2 = (‖v‖ * ‖s‖)^2 := by
    rw [mul_pow, hv, hs]; ring
  have exactAngle := congrArg (fun t : ℝ => t * (‖v‖ * ‖s‖)^2) (angleIdentity hg hgt.le ht)
  calc
    |inner ℝ v s| ≤ a*x + b*y := by
      rw [split_inner D v s]
      exact (abs_add_le ..).trans (add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..))
    _ ≤ angleConstant γ θ * ‖v‖ * ‖s‖ := by
      apply le_of_sq_le_sq _ (by unfold angleConstant; positivity)
      nlinarith only [sqsep, pyth, exactAngle]

/-- The floor is tested on the full shell S. The ceiling concerns precisely the field v. -/
theorem shell_projection_le (D S : Submodule ℝ H) [D.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] {γ θ : ℝ} (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1)
    (floor : ∀ s ∈ S, θ * ‖s‖^2 ≤ ‖D.starProjection s‖^2)
    (v : H) (upper : ‖D.starProjection v‖^2 ≤ γ * ‖v‖^2) :
    ‖S.starProjection v‖ ≤ angleConstant γ θ * ‖v‖ := by
  have h := inner_le_angle D hg hgt ht v (S.starProjection v) upper
    (floor _ (S.starProjection_apply_mem v))
  have eq : inner ℝ v (S.starProjection v) = ‖S.starProjection v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)]
  rw [eq, abs_of_nonneg (sq_nonneg _), pow_two] at h
  by_cases pos : 0 < ‖S.starProjection v‖
  · exact le_of_mul_le_mul_right h pos
  · rw [le_antisymm (le_of_not_gt pos) (norm_nonneg _)]
    unfold angleConstant
    positivity

/-- Bound on every input after projection onto the selected band E. -/
theorem shell_band_norm_le (D S E : Submodule ℝ H) [D.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] [E.HasOrthogonalProjection] {γ θ : ℝ}
    (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1)
    (floor : ∀ s ∈ S, θ * ‖s‖^2 ≤ ‖D.starProjection s‖^2)
    (ceiling : ∀ v ∈ E, ‖D.starProjection v‖^2 ≤ γ * ‖v‖^2) :
    ‖S.starProjection.comp E.starProjection‖ ≤ angleConstant γ θ := by
  have hc : 0 ≤ angleConstant γ θ := by unfold angleConstant; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  exact (shell_projection_le D S hg hgt ht floor _ (ceiling _ (E.starProjection_apply_mem v))).trans
    (mul_le_mul_of_nonneg_left (E.norm_starProjection_apply_le v) hc)

/-- When K is the weak kernel and Z is the complete native space, the augmented
detector projects onto the complement of the native-orthogonal weak kernel. -/
abbrev augmented (K Z : Submodule ℝ H) := (K ⊓ Zᗮ)ᗮ

theorem augmented_projection (K Z : Submodule ℝ H) [K.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [(K ⊓ Zᗮ).HasOrthogonalProjection] (hZ : Z ≤ K) (x : H) :
    (augmented K Z).starProjection x = Kᗮ.starProjection x + Z.starProjection x := by
  rw [Submodule.starProjection_orthogonal_val, quotient_projection K Z hZ,
    Submodule.starProjection_orthogonal_val]
  abel

theorem augmented_energy (K Z : Submodule ℝ H) [K.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [(K ⊓ Zᗮ).HasOrthogonalProjection] (hZ : Z ≤ K) (x : H) :
    ‖(augmented K Z).starProjection x‖^2 =
      ‖Kᗮ.starProjection x‖^2 + ‖Z.starProjection x‖^2 := by
  rw [augmented_projection K Z hZ]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.inner_left_of_mem_orthogonal (hZ (Z.starProjection_apply_mem x))
      (Kᗮ.starProjection_apply_mem x))

/-- Completing squares for feasible gradient and native lifts gives an exact lower
form, suitable for a finite shell certificate. -/
theorem augmented_lifts_lower (K Z : Submodule ℝ H) [K.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [(K ⊓ Zᗮ).HasOrthogonalProjection] (hZ : Z ≤ K)
    (s g n : H) (hg : g ∈ Kᗮ) (hn : n ∈ Z) :
    (2 * inner ℝ s g - ‖g‖^2) + (2 * inner ℝ s n - ‖n‖^2) ≤
      ‖(augmented K Z).starProjection s‖^2 := by
  have lower (P : Submodule ℝ H) [P.HasOrthogonalProjection] (x : H) (hx : x ∈ P) :
      2 * inner ℝ s x - ‖x‖^2 ≤ ‖P.starProjection s‖^2 := by
    have h := norm_sub_sq_real (P.starProjection s) x
    rw [P.inner_starProjection_left_eq_right, P.starProjection_eq_self_iff.mpr hx] at h
    linarith only [h, sq_nonneg ‖P.starProjection s - x‖]
  rw [augmented_energy K Z hZ]
  exact add_le_add (lower Kᗮ g hg) (lower Z n hn)

/-- A native field split into a retained and discarded piece gives opposite controls
for the weak-only and complete augmented tests. -/
theorem native_crop_control (K Z : Submodule ℝ H) [K.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [(K ⊓ Zᗮ).HasOrthogonalProjection] (hZ : Z ≤ K)
    (z r : H) (native : z + r ∈ Z) :
    ‖Kᗮ.starProjection z‖ ≤ ‖r‖ ∧ ‖z‖^2 - ‖r‖^2 ≤ ‖(augmented K Z).starProjection z‖^2 := by
  have cropped (P : Submodule ℝ H) [P.HasOrthogonalProjection] (hz : P.starProjection (z+r) = 0) :
      ‖P.starProjection z‖ ≤ ‖r‖ := by
    rw [map_add, add_eq_zero_iff_eq_neg] at hz
    rw [hz, norm_neg]
    exact P.norm_starProjection_apply_le r
  have hweak := cropped Kᗮ (K.starProjection_orthogonal_apply_eq_zero (hZ native))
  have hfull : z+r ∈ augmented K Z := by
    apply (Submodule.orthogonal_le (show K ⊓ Zᗮ ≤ Zᗮ from inf_le_right))
    exact Z.le_orthogonal_orthogonal native
  have hc := cropped (augmented K Z)ᗮ ((augmented K Z).starProjection_orthogonal_apply_eq_zero hfull)
  exact ⟨hweak, by linarith only [pow_le_pow_left₀ (norm_nonneg _) hc 2,
    (augmented K Z).norm_sq_eq_add_norm_sq_starProjection z]⟩

/-- A partial native correction missing the retained field can only see the discarded
mass, even though the complete native correction sees almost the entire retained field. -/
theorem incomplete_native_crop (K Z Y : Submodule ℝ H) [K.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] [Y.HasOrthogonalProjection] [(K ⊓ Zᗮ).HasOrthogonalProjection]
    (hZ : Z ≤ K) (z r : H) (native : z + r ∈ Z) (miss : z ∈ Yᗮ) :
    ‖Kᗮ.starProjection z‖^2 + ‖Y.starProjection z‖^2 ≤ ‖r‖^2 ∧
    ‖z‖^2 - ‖r‖^2 ≤ ‖(augmented K Z).starProjection z‖^2 := by
  obtain ⟨weak, full⟩ := native_crop_control K Z hZ z r native
  rw [Y.starProjection_apply_eq_zero_iff.mpr miss, norm_zero, zero_pow (by decide), add_zero]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) weak 2, full⟩

/-- A squared native singular floor on the part of S orthogonal to C controls the
reverse observation on native-orthogonal inputs. This only uses projection geometry. -/
theorem transverse_of_native (S C N : Submodule ℝ H) [S.HasOrthogonalProjection]
    [N.HasOrthogonalProjection] (hCS : C ≤ S) {σ : ℝ} (hσ : σ ≤ 1)
    (singular : ∀ s ∈ S, s ∈ Cᗮ → σ * ‖s‖^2 ≤ ‖N.starProjection s‖^2)
    (y : H) (hyN : y ∈ Nᗮ) (hyC : y ∈ Cᗮ) :
    ‖S.starProjection y‖^2 ≤ (1-σ)*‖y‖^2 := by
  let s := S.starProjection y
  have hs : s ∈ S := S.starProjection_apply_mem y
  have hc : s ∈ Cᗮ := by
    intro c h
    change inner ℝ c (S.starProjection y) = 0
    rw [← S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr (hCS h)]
    exact Submodule.inner_right_of_mem_orthogonal h hyC
  have cap : ‖Nᗮ.starProjection s‖ ≤ Real.sqrt (1-σ) * ‖s‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hσ)]
    linarith only [N.norm_sq_eq_add_norm_sq_starProjection s, singular s hs hc,
      show (1-σ)*‖s‖^2 = ‖s‖^2-σ*‖s‖^2 by ring]
  have pair : inner ℝ y (Nᗮ.starProjection s) = ‖s‖^2 := by
    rw [← Nᗮ.inner_starProjection_left_eq_right, Nᗮ.starProjection_eq_self_iff.mpr hyN,
      ← real_inner_self_eq_norm_sq]
    change inner ℝ y (S.starProjection y) = inner ℝ (S.starProjection y) s
    rw [S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hs]
  have product : ‖s‖*‖s‖ ≤ (Real.sqrt (1-σ)*‖y‖)*‖s‖ := by
    calc
      _ = inner ℝ y (Nᗮ.starProjection s) := by rw [pair, pow_two]
      _ ≤ ‖y‖*‖Nᗮ.starProjection s‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖*(Real.sqrt (1-σ)*‖s‖) := mul_le_mul_of_nonneg_left cap (norm_nonneg _)
      _ = _ := by ring
  have bound : ‖s‖ ≤ Real.sqrt (1-σ)*‖y‖ := by
    by_cases pos : 0 < ‖s‖
    · exact le_of_mul_le_mul_right product pos
    · rw [le_antisymm (le_of_not_gt pos) (norm_nonneg _)]
      positivity
  have sqbound := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hσ)] at sqbound

/-- A constrained shell C inside the full shell S needs a transverse observation
in addition to its weak floor. In the five-cell application C = S ⊓ U, where U is
the native quotient, and σ is a lower bound on the squared nonzero native singular values. -/
theorem constrained_shell_sq (D S C U : Submodule ℝ H) [D.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] [C.HasOrthogonalProjection] (hCS : C ≤ S) (hCU : C ≤ U)
    {γ δ σ : ℝ} (hg : 0 ≤ γ) (hgd : γ < δ) (hd : δ ≤ 1) (hσ : 0 ≤ σ)
    (floor : ∀ s ∈ C, δ * ‖s‖^2 ≤ ‖D.starProjection s‖^2)
    (transverse : ∀ y ∈ U, y ∈ Cᗮ → ‖S.starProjection y‖^2 ≤ (1-σ)*‖y‖^2)
    (v : H) (hv : v ∈ U) (upper : ‖D.starProjection v‖^2 ≤ γ * ‖v‖^2) :
    ‖S.starProjection v‖^2 ≤ (1 - σ*(1-angleConstant γ δ ^ 2))*‖v‖^2 := by
  let x := C.starProjection v
  let y := Cᗮ.starProjection v
  have hx : x ∈ C := C.starProjection_apply_mem v
  have hy : y ∈ Cᗮ := Cᗮ.starProjection_apply_mem v
  have hxy : x + y = v := C.starProjection_add_starProjection_orthogonal v
  have hU : y ∈ U := by
    change Cᗮ.starProjection v ∈ U
    rw [C.starProjection_orthogonal_val]
    exact U.sub_mem hv (hCU hx)
  have orth : inner ℝ x (S.starProjection y) = 0 := by
    rw [← S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr (hCS hx)]
    exact Submodule.inner_right_of_mem_orthogonal hx hy
  have split : ‖S.starProjection v‖^2 = ‖x‖^2 + ‖S.starProjection y‖^2 := by
    rw [← hxy, map_add, S.starProjection_eq_self_iff.mpr (hCS hx)]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  have mx : ‖x‖^2 ≤ (angleConstant γ δ * ‖v‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (shell_projection_le D C hg hgd hd floor v upper) 2
  have mass : ‖v‖^2 = ‖x‖^2 + ‖y‖^2 := C.norm_sq_eq_add_norm_sq_starProjection v
  rw [split]
  nlinarith only [transverse y hU hy, mul_le_mul_of_nonneg_left mx hσ, mass,
    congrArg (fun a : ℝ => σ*a) mass]

/-- Outward rational endpoint for the spectral ceiling, conditional on a
23/100 shell floor. The proof only squares nonnegative quantities. -/
theorem order320_angle_rational :
    angleConstant (2299/10000) (23/100) ^ 2 < (499999992941/500000000000 : ℝ) := by
  let a := Real.sqrt (2299/10000) * Real.sqrt (23/100)
  let b := Real.sqrt (1 - 2299/10000) * Real.sqrt (1 - 23/100)
  have ha : a^2 = (2299/10000 : ℝ)*(23/100) := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  have hb : b^2 = (1-2299/10000 : ℝ)*(1-23/100) := by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  have cross : 2*a*b < 499999992941/500000000000 - (a^2 + b^2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by rw [ha, hb]; norm_num)
    rw [show (2*a*b)^2 = 4*a^2*b^2 by ring, ha, hb]
    norm_num
  change (a+b)^2 < _
  linarith only [show (a+b)^2 = a^2 + b^2 + 2*a*b by ring, cross]

namespace FiveCell

open RangeCertificate RectangularSweep SelectedBand
open RectangularSweep.RT0Weak (weakKernel gradients)
open SelectedBand.FiveCell (trial operator)

local instance (k : ℕ) : FiniteDimensional ℝ (trial k) := LinearMap.finiteDimensional_range _
local instance (k : ℕ) : FiniteDimensional ℝ (nativeQuotient k) :=
  Submodule.finiteDimensional_inf_left _ _

abbrev terminal (k : ℕ) := trial k ⊓ (trial (k-1))ᗮ

local instance (k : ℕ) : FiniteDimensional ℝ (terminal k) := Submodule.finiteDimensional_inf_left _ _
local instance (k : ℕ) : (weakKernel ⊓ (nativeSpace k)ᗮ).HasOrthogonalProjection := by
  letI : CompleteSpace ↥(weakKernel ⊓ (nativeSpace k)ᗮ : Submodule ℝ PatchField) :=
    (gradients.isClosed_orthogonal.inter (nativeSpace k).isClosed_orthogonal).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The exact augmented detector is bounded below at each fixed order, already
on the whole broken trial space. Its finite-dimensional inverse supplies the positive
constant. This existence result gives no numerical threshold or uniform margin. -/
theorem fixed_order_positive (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ trial k,
    δ * ‖v‖^2 ≤ ‖weakKernelᗮ.starProjection v‖^2 + ‖(nativeSpace k).starProjection v‖^2 := by
  let D := augmented weakKernel (nativeSpace k)
  let F : trial k →ₗ[ℝ] PatchField := D.starProjection.toLinearMap.comp (trial k).subtype
  have ker : LinearMap.ker F = ⊥ := by
    apply bot_unique
    intro x hx
    change D.starProjection (x : PatchField) = 0 at hx
    have hz := D.starProjection_apply_eq_zero_iff.mp hx
    change (x : PatchField) ∈ (weakKernel ⊓ (nativeSpace k)ᗮ)ᗮᗮ at hz
    rw [Submodule.orthogonal_orthogonal] at hz
    have hn : (x : PatchField) ∈ nativeSpace k := ⟨x.property, hz.1⟩
    have z := Submodule.inner_right_of_mem_orthogonal hn hz.2
    change x = 0
    exact Subtype.ext (inner_self_eq_zero.mp z)
  obtain ⟨L, pos, low⟩ := F.exists_antilipschitzWith ker
  have hL : 0 < (L : ℝ) := pos
  refine ⟨((L:ℝ)⁻¹)^2, by positivity, ?_⟩
  intro v hv
  let x : trial k := ⟨v,hv⟩
  have boundX : ‖x‖ ≤ (L:ℝ)*‖F x‖ := by
    simpa only [dist_zero_right, map_zero] using low.le_mul_dist x 0
  have bound : ‖v‖ ≤ (L:ℝ)*‖D.starProjection v‖ := boundX
  have scaled : (L:ℝ)⁻¹*‖v‖ ≤ ‖D.starProjection v‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hL).mpr (by linarith)
  have squared := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hL.le) (norm_nonneg v)) scaled 2
  rwa [mul_pow, augmented_energy weakKernel (nativeSpace k) inf_le_right] at squared

/-- On the actual intact five-cell space, the spectral band supplies its weak ceiling.
The only unknown physical bound is the augmented floor on the entire terminal shell. -/
theorem selected_shell_le {k : ℕ} {β γ θ : ℝ} (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1)
    (floor : ∀ s ∈ terminal k, θ * ‖s‖^2 ≤
      ‖weakKernelᗮ.starProjection s‖^2 + ‖(nativeSpace k).starProjection s‖^2)
    {u : nativeQuotient k} (hu : u ∈ space (operator k) β γ) :
    ‖band (trial (k-1)) (trial k) (u : PatchField)‖ ≤ angleConstant γ θ * ‖u‖ := by
  let D := augmented weakKernel (nativeSpace k)
  have hn : nativeSpace k ≤ weakKernel := inf_le_right
  have energy := (rayleigh_band _ (physical_symmetric (nativeQuotient k) weakKernelᗮ) hu).2
  rw [physical_energy] at energy
  have upper : ‖D.starProjection (u : PatchField)‖^2 ≤ γ * ‖u‖^2 := by
    rw [augmented_energy weakKernel (nativeSpace k) hn,
      (nativeSpace k).starProjection_apply_eq_zero_iff.mpr u.property.2, norm_zero, zero_pow (by decide), add_zero]
    exact energy
  have h := shell_projection_le D (terminal k) hg hgt ht (fun s hs => by
    rw [augmented_energy weakKernel (nativeSpace k) hn]; exact floor s hs) (u : PatchField) upper
  change ‖(trial k).starProjection (u : PatchField) - (trial (k-1)).starProjection (u : PatchField)‖ ≤ _
  exact (quotient_projection (trial k) (trial (k-1)) (SelectedBand.FiveCell.trial_mono (by omega)) _)
    ▸ h

abbrev constrained (k : ℕ) := terminal k ⊓ nativeQuotient k

local instance (k : ℕ) : FiniteDimensional ℝ (constrained k) := Submodule.finiteDimensional_inf_left _ _

/-- The alternative five-cell certificate checks the weak floor on the constrained
shell and the squared native singular floor on its shell-orthogonal complement. -/
theorem selected_constrained_sq {k : ℕ} {β γ δ σ : ℝ}
    (hg : 0 ≤ γ) (hgd : γ < δ) (hd : δ ≤ 1) (hs0 : 0 ≤ σ) (hs1 : σ ≤ 1)
    (floor : ∀ s ∈ constrained k, δ * ‖s‖^2 ≤ ‖weakKernelᗮ.starProjection s‖^2)
    (singular : ∀ s ∈ terminal k, s ∈ (constrained k)ᗮ →
      σ * ‖s‖^2 ≤ ‖(nativeSpace k).starProjection s‖^2)
    {u : nativeQuotient k} (hu : u ∈ space (operator k) β γ) :
    ‖band (trial (k-1)) (trial k) (u : PatchField)‖^2 ≤
      (1-σ*(1-angleConstant γ δ ^ 2))*‖u‖^2 := by
  have energy := (rayleigh_band _ (physical_symmetric (nativeQuotient k) weakKernelᗮ) hu).2
  rw [physical_energy] at energy
  have transverse (y : PatchField) (hy : y ∈ nativeQuotient k) (hc : y ∈ (constrained k)ᗮ) :=
    transverse_of_native (terminal k) (constrained k) (nativeSpace k) inf_le_left hs1 singular y hy.2 hc
  have h := constrained_shell_sq weakKernelᗮ (terminal k) (constrained k) (nativeQuotient k)
    inf_le_left inf_le_right hg hgd hd hs0 floor transverse (u : PatchField) u.property energy
  change ‖(trial k).starProjection (u : PatchField) - (trial (k-1)).starProjection (u : PatchField)‖^2 ≤ _
  exact (quotient_projection (trial k) (trial (k-1)) (SelectedBand.FiveCell.trial_mono (by omega)) _)
    ▸ h

/-- Conditional rational observation on the entire registered degree-320 band. -/
theorem selected320_rational
    (floor : ∀ s ∈ terminal 320, (23/100 : ℝ)*‖s‖^2 ≤
      ‖weakKernelᗮ.starProjection s‖^2 + ‖(nativeSpace 320).starProjection s‖^2)
    {u : nativeQuotient 320} (hu : u ∈ SelectedBand.FiveCell.selected) (hn : ‖u‖ = 1) :
    ‖band (trial 319) (trial 320) (u : PatchField)‖^2 < (499999992941/500000000000 : ℝ) := by
  have h := selected_shell_le (γ := 2299/10000) (θ := 23/100) (by norm_num)
    (by norm_num) (by norm_num) floor hu
  rw [hn, mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_lt order320_angle_rational

end FiveCell

namespace Sharpness

/-- A two-dimensional real model realizes both endpoint energies exactly. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def vec (a b : ℝ) : Plane := !₂[a,b]
private def ray (t : ℝ) := vec (Real.sqrt t) (Real.sqrt (1-t))
private def detector : Submodule ℝ Plane := ℝ ∙ vec 1 0

private theorem vec_inner (a b c d : ℝ) :
    inner ℝ (vec a b) (vec c d) = a*c + b*d := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem vec_norm (a b : ℝ) : ‖vec a b‖^2 = a^2+b^2 := by
  rw [← real_inner_self_eq_norm_sq, vec_inner]; ring

private theorem ray_unit {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖ray t‖ = 1 := by
  have h : ‖ray t‖^2 = 1 := by
    rw [ray, vec_norm, Real.sq_sqrt h0, Real.sq_sqrt (by linarith : 0 ≤ 1-t)]
    ring
  nlinarith only [h, norm_nonneg (ray t)]

private theorem ray_energy {t : ℝ} (h0 : 0 ≤ t) :
    ‖detector.starProjection (ray t)‖^2 = t := by
  rw [detector, Submodule.starProjection_singleton, ray, vec_inner, vec_norm, norm_smul,
    mul_pow, vec_norm, Real.norm_eq_abs]
  change |(1 * Real.sqrt t + 0 * Real.sqrt (1-t)) / (1^2 + 0^2)|^2 * (1^2 + 0^2) = t
  simpa using Real.sq_sqrt h0

private theorem line_energy {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (w : Plane)
    (hw : w ∈ ℝ ∙ ray t) : ‖detector.starProjection w‖^2 = t * ‖w‖^2 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, norm_smul, norm_smul, mul_pow, ray_energy h0, ray_unit h0 h1]
  ring

/-- At every admissible pair of endpoints the entire operator bound is attained
by two lines in the unit plane. A fixed separation can persist through every degree. -/
theorem attained {γ θ : ℝ} (hg : 0 ≤ γ) (hgt : γ < θ) (ht : θ ≤ 1) :
    ∃ D S E : Submodule ℝ Plane,
      (∀ s ∈ S, ‖D.starProjection s‖^2 = θ * ‖s‖^2) ∧
      (∀ v ∈ E, ‖D.starProjection v‖^2 = γ * ‖v‖^2) ∧
      ‖S.starProjection.comp E.starProjection‖ = angleConstant γ θ := by
  let S := ℝ ∙ ray θ
  let E := ℝ ∙ ray γ
  have hg1 := hgt.le.trans ht
  have ht0 := hg.trans hgt.le
  have fs := line_energy ht0 ht
  have ce := line_energy hg hg1
  refine ⟨detector, S, E, fs, ce, le_antisymm
    (shell_band_norm_le detector S E hg hgt ht (fun x hx => (fs x hx).ge) (fun x hx => (ce x hx).le)) ?_⟩
  have h := (S.starProjection.comp E.starProjection).le_opNorm (ray γ)
  rw [ContinuousLinearMap.comp_apply, E.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _),
    ray_unit hg hg1, mul_one] at h
  have showNorm : ‖S.starProjection (ray γ)‖ = angleConstant γ θ := by
    change ‖(ℝ ∙ ray θ).starProjection (ray γ)‖ = _
    rw [Submodule.starProjection_singleton, ray_unit ht0 ht, one_pow,
      norm_smul, ray_unit ht0 ht, mul_one, Real.norm_eq_abs]
    change |inner ℝ (vec _ _) (vec _ _) / (1 : ℝ)| = _
    rw [div_one, vec_inner, abs_of_nonneg (by positivity), angleConstant]
    ring
  rwa [showNorm] at h

end Sharpness

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TerminalShellCoercivity
