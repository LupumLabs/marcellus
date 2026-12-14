import Navier.Semantics.DriftSlab
import Navier.Semantics.DriftRelaxationAtlas

/-! The kinetic main bound on the no-slip slab profile.

`DriftSlab` proves the main bound of a slab slice on the curvature rows only
(`sharp_mainBound_of_rows_slab`), and the kinetic route of `DriftSharpKinetic` reads exactly
self-similar slices (`kinetic_mainBound_of_relaxation`). Here the kinetic route reads slab
slices under the same rows; only the tail word is read at a larger constant.

At one time the shear is `G` with `|G (1 - δ x / h) - S γ (x)| ≤ |S| erfc (h / δ - x / 2)` on
`[0, h / δ]`, `γ = erfc (· / 2)`, `16 δ ≤ h`. The defect goes into the shape: on `[0, 16]`,
`G (1 - δ x / h) = S γ' (x)` with `γ' = G (1 - δ x / h) / S`, and there
`|γ' - γ| ≤ erfc (h / δ - 8) ≤ exp (-64)`. The shear form is linear in the shape and
`|β_{γ'} (f) - β_γ (f)| ≤ ε L ‖f‖²` for `|γ' - γ| ≤ ε` (`shearPair_sub_le`), so a relaxation of
`γ` at `(a, b, k)` is one of `γ'` at `(a', b, k + |a'| ε L)` for `|a'| ≤ |a|`
(`relaxation_of_close`); take `a' = |α S| δ`, the exact amplitude. Below the layer the remote
functional of `G` is at most `514 α² S² δ² exp (-128)` (`slab_remote_le`: twice the
self-similar part, E12, and twice the image part, `slab_decay`). With `T ≥ 4096 exp (-128)`
(`tail_word_ge_kinetic`; the kernel's `T = 2^-128 / (64 π_lo)` is above it by a factor above
`10^11`) and the remote row `α² S₁² δ₁² T ≤ r²`, the remote functional and the relaxation
defect `16 |α S| δ exp (-64)` each fit in `r / 2`. So `mainBound_of_relaxation_kinetic` applies
at the words `(k + 16 |α S| δ exp (-64), r / 2)`, whose two kinetic rows the cell's rows imply
(`kinetic_mainBound_of_relaxation_slab`, `kinetic_cellPort_of_relaxation_slab`). -/

namespace Navier.Semantics.DriftSlabKinetic

open Real Set Filter MeasureTheory
open FreeSurfaceVertical FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace DriftLoad DriftPort DriftRows DriftRelaxation DriftSharp
open DriftSharpPort DriftSharpKinetic DriftRelaxationAtlas Erfc ErfcShape DriftSlab
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The tail word -/

/-- The kernel's tail word `2^-128 / (64 π_lo)` is at least `4096 exp (-128)` for
`0 < π_lo ≤ π`: `exp 128 ≥ 2.7^128 ≥ 2^148`. -/
theorem tail_word_ge_kinetic {πlo : ℝ} (hpos : 0 < πlo) (hle : πlo ≤ π) :
    4096 * exp (-128) ≤ (2 ^ 128 : ℝ)⁻¹ / (64 * πlo) := by
  have e1 : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have e128 : (2.7 : ℝ) ^ 128 ≤ exp 128 := by
    calc (2.7 : ℝ) ^ 128 ≤ exp 1 ^ 128 := pow_le_pow_left₀ (by norm_num) e1 128
      _ = exp 128 := by rw [← exp_nat_mul]; norm_num
  have small : exp (-128) ≤ ((2.7 : ℝ) ^ 128)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) e128
  have four : πlo ≤ 4 := hle.trans pi_le_four
  have lower : (2 ^ 128 : ℝ)⁻¹ / 256 ≤ (2 ^ 128 : ℝ)⁻¹ / (64 * πlo) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have numeric : 4096 * ((2.7 : ℝ) ^ 128)⁻¹ ≤ (2 ^ 128 : ℝ)⁻¹ / 256 := by norm_num
  linarith

/-- The basis tail word is a kinetic slab tail word under the basis rows and the pi words. -/
theorem tailConstant_slab_kinetic {b : DriftSharpMeaning.SharpBasis}
    (basis : DriftSharpMeaning.SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) :
    4096 * exp (-128) ≤ b.tailConstant :=
  tail_word_ge_kinetic basis.piLowerWord pi.1

/-! ### A relaxation of a close shape -/

/-- `(∫_0^L |u|)² ≤ L ∫_0^L u²` for `u` continuous on `[0, L]`. -/
theorem abs_integral_sq_le {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, |u x|) ^ 2 ≤ L * ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  set m := ∫ x in (0 : ℝ)..L, |u x| with hm
  set v := ∫ x in (0 : ℝ)..L, u x ^ 2 with hv
  set c := m / L with hc
  have i1 : IntervalIntegrable (fun x => u x ^ 2) MeasureTheory.volume 0 L :=
    (hu.pow 2).intervalIntegrable_of_Icc hL.le
  have i2 : IntervalIntegrable (fun x => |u x|) MeasureTheory.volume 0 L :=
    (continuous_abs.comp_continuousOn hu).intervalIntegrable_of_Icc hL.le
  have nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, (|u x| - c) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have expand : ∫ x in (0 : ℝ)..L, (|u x| - c) ^ 2 = v - 2 * c * m + c ^ 2 * L := by
    have e : (fun x => (|u x| - c) ^ 2) = fun x => u x ^ 2 - 2 * c * |u x| + c ^ 2 := by
      funext x
      rw [sub_sq, sq_abs]
      ring
    rw [e, intervalIntegral.integral_add (i1.sub (i2.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have key : L * (v - 2 * c * m + c ^ 2 * L) = L * v - m ^ 2 := by
    rw [hc]
    field_simp
    ring
  nlinarith [mul_nonneg hL.le nonneg]

/-- **The shear form of a close shape.** For `γ` continuous on `[0, L]`, a shape `γ'` within `ε`
of `γ` there whose form integrand is integrable, and a layer profile `f`,
`|β_{γ'} (f) - β_γ (f)| ≤ ε L ‖f‖²`: the primitives are below `∫_0^L |f_i|` and
`(∫_0^L |f_i|)² ≤ L ‖f_i‖²`. -/
theorem shearPair_sub_le {γ γ' : ℝ → ℝ} {L ε : ℝ} (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L))
    (close : ∀ x ∈ Icc 0 L, |γ' x - γ x| ≤ ε) (f : LayerProfile L)
    (integrable : IntervalIntegrable (fun x => γ' x * (f.value 1 x *
      surfacePrimitive (f.value 0) x - f.value 0 x * surfacePrimitive (f.value 1) x))
      MeasureTheory.volume 0 L) :
    |shearPair γ' L f.value f.value - shearPair γ L f.value f.value| ≤
      ε * L * phaseNorm L f.value := by
  set u := f.value with hu_def
  have hu (i : Fin 2) : ContinuousOn (u i) (Icc 0 L) := f.continuousOn hL.le i
  have habs (i : Fin 2) : IntervalIntegrable (fun x => |u i x|) MeasureTheory.volume 0 L :=
    (continuous_abs.comp_continuousOn (hu i)).intervalIntegrable_of_Icc hL.le
  set m : Fin 2 → ℝ := fun i => ∫ x in (0 : ℝ)..L, |u i x| with hm
  have m0 (i : Fin 2) : 0 ≤ m i := intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _
  have prim (i : Fin 2) : ∀ x ∈ Icc 0 L, |surfacePrimitive (u i) x| ≤ m i := by
    intro x hx
    unfold surfacePrimitive
    calc |∫ t in (0 : ℝ)..x, u i t| ≤ ∫ t in (0 : ℝ)..x, |u i t| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ t in (0 : ℝ)..L, |u i t| :=
          intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) le_rfl hx.1 hx.2
            (Eventually.of_forall fun t => abs_nonneg _) (habs i)
  have hW (i : Fin 2) : ContinuousOn (surfacePrimitive (u i)) (Icc 0 L) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      ((hu i).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le)
      (left_mem_uIcc (b := L))
    rwa [uIcc_of_le hL.le] at h
  set Φ : ℝ → ℝ := fun x => u 1 x * surfacePrimitive (u 0) x - u 0 x * surfacePrimitive (u 1) x
    with hΦ_def
  have hΦ : ContinuousOn Φ (Icc 0 L) := ((hu 1).mul (hW 0)).sub ((hu 0).mul (hW 1))
  have hγΦ : IntervalIntegrable (fun x => γ x * Φ x) MeasureTheory.volume 0 L :=
    (hγ.mul hΦ).intervalIntegrable_of_Icc hL.le
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (close 0 ⟨le_rfl, hL.le⟩)
  have diff : shearPair γ' L u u - shearPair γ L u u =
      ∫ x in (0 : ℝ)..L, (γ' x - γ x) * Φ x := by
    unfold shearPair
    rw [← intervalIntegral.integral_sub integrable hγΦ]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hΦ_def]
    ring
  have bound : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Ioc 0 L →
      ‖(γ' x - γ x) * Φ x‖ ≤ ε * (|u 1 x| * m 0 + |u 0 x| * m 1) := by
    refine Eventually.of_forall fun x hx => ?_
    have hx' : x ∈ Icc 0 L := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_mul]
    have φ : |Φ x| ≤ |u 1 x| * m 0 + |u 0 x| * m 1 := by
      calc |Φ x| ≤ |u 1 x * surfacePrimitive (u 0) x| + |u 0 x * surfacePrimitive (u 1) x| :=
            abs_sub _ _
        _ ≤ |u 1 x| * m 0 + |u 0 x| * m 1 := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (prim 0 x hx') (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (prim 1 x hx') (abs_nonneg _))
    exact mul_le_mul (close x hx') φ (abs_nonneg _) ε0
  have hg : IntervalIntegrable (fun x => ε * (|u 1 x| * m 0 + |u 0 x| * m 1))
      MeasureTheory.volume 0 L :=
    (((habs 1).mul_const _).add ((habs 0).mul_const _)).const_mul _
  have total := intervalIntegral.norm_integral_le_of_norm_le hL.le bound hg
  have value : ∫ x in (0 : ℝ)..L, ε * (|u 1 x| * m 0 + |u 0 x| * m 1) = ε * (2 * (m 0 * m 1)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((habs 1).mul_const _) ((habs 0).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp only [hm]
    ring
  have cs0 := abs_integral_sq_le hL (hu 0)
  have cs1 := abs_integral_sq_le hL (hu 1)
  have norm : phaseNorm L u = (∫ x in (0 : ℝ)..L, u 0 x ^ 2) + ∫ x in (0 : ℝ)..L, u 1 x ^ 2 := by
    rw [phaseNorm, Fin.sum_univ_two]
  have young : 2 * (m 0 * m 1) ≤ L * phaseNorm L u := by
    rw [norm]
    nlinarith [sq_nonneg (m 0 - m 1)]
  rw [diff, ← Real.norm_eq_abs]
  calc _ ≤ ε * (2 * (m 0 * m 1)) := total.trans (le_of_eq value)
    _ ≤ ε * (L * phaseNorm L u) := mul_le_mul_of_nonneg_left young ε0
    _ = ε * L * phaseNorm L u := by ring

/-- **A relaxation of a close shape.** A relaxation of a continuous `γ` at `(a, b, k)` on
`[0, L]`, `0 < L`, `0 ≤ b`, gives one of every shape `γ'` within `ε` of `γ` on `[0, L]` at
`(a', b, k + |a'| ε L)` for `|a'| ≤ |a|`. Where the form integrand of `γ'` is not integrable
its form is zero. -/
theorem relaxation_of_close {γ γ' : ℝ → ℝ} {L a a' b k ε : ℝ} (hL : 0 < L)
    (hγ : ContinuousOn γ (Icc 0 L)) (relax : RelaxationBound γ L a b k) (ha : |a'| ≤ |a|)
    (hb : 0 ≤ b) (close : ∀ x ∈ Icc 0 L, |γ' x - γ x| ≤ ε) :
    RelaxationBound γ' L a' b (k + |a'| * ε * L) := by
  intro f
  have k0 : 0 ≤ k := rate_nonneg_of_relaxation hL relax
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (close 0 ⟨le_rfl, hL.le⟩)
  have slope := phaseNorm_nonneg hL.le f.slope
  have value := phaseNorm_nonneg hL.le f.value
  have extra : 0 ≤ |a'| * ε * L * phaseNorm L f.value := by positivity
  by_cases integrable : IntervalIntegrable (fun x => γ' x * (f.value 1 x *
      surfacePrimitive (f.value 0) x - f.value 0 x * surfacePrimitive (f.value 1) x))
      MeasureTheory.volume 0 L
  · have near := (relaxation_mono hL.le relax ha le_rfl le_rfl) f
    have diff := shearPair_sub_le hL hγ close f integrable
    have split : |a' * shearPair γ' L f.value f.value| ≤ |a' * shearPair γ L f.value f.value| +
        |a'| * (ε * L * phaseNorm L f.value) := by
      have e : a' * shearPair γ' L f.value f.value = a' * shearPair γ L f.value f.value +
          a' * (shearPair γ' L f.value f.value - shearPair γ L f.value f.value) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left diff (abs_nonneg _)
    have e : |a'| * (ε * L * phaseNorm L f.value) = |a'| * ε * L * phaseNorm L f.value := by ring
    rw [e] at split
    linarith
  · have zero : shearPair γ' L f.value f.value = 0 := intervalIntegral.integral_undef integrable
    rw [zero, mul_zero, abs_zero]
    positivity

/-! ### The remote functional of a slab slice -/

/-- **The remote functional of a slab slice.** For a shear `G` within the slab bracket of the
step shape over `[0, h / δ]` and `16 δ ≤ h`, the remote functional below the layer `[0, 16]` is
at most `514 α² S² δ² exp (-128)`: twice the remote functional of the self-similar part
`S γ (h (1 - s) / δ)` (E12) and twice the image part, `|G - S γ| ≤ |S| exp (-(h / δ)² / 4)` over
the depth (`slab_decay`). -/
theorem slab_remote_le {α h δ S : ℝ} {G : ℝ → ℝ} (depth : 0 < h) (layer : 0 < δ)
    (inside : δ * 16 ≤ h)
    (near : ∀ x ∈ Icc 0 (h / δ), |G (1 - δ / h * x) - S * shape x| ≤ |S| * erfc (h / δ - x / 2)) :
    α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..(1 - δ / h * 16), (1 - s) * G s ^ 2 ≤
      514 * (α ^ 2 * S ^ 2 * δ ^ 2 * exp (-128)) := by
  have R16 : 16 ≤ h / δ := by rw [le_div_iff₀ layer]; linarith
  set s0 := 1 - δ / h * 16 with hs0
  have s0mem : s0 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by have : 0 ≤ δ / h * 16 := by positivity
                   linarith⟩
    rw [hs0, div_mul_eq_mul_div, sub_nonneg, div_le_one depth]
    exact inside
  set E := exp (-(h / δ) ^ 2 / 2) with hE
  have bound0 : 0 ≤ 514 * (α ^ 2 * S ^ 2 * δ ^ 2 * exp (-128)) := by positivity
  -- the self-similar part
  set G₁ : ℝ → ℝ := fun s => S * shape (h * (1 - s) / δ) with hG₁
  have shape₁ : ∀ x, G₁ (1 - δ / h * x) = S * shape x := by
    intro x
    simp only [hG₁]
    congr 2
    field_simp
    ring
  have cont₁ : Continuous G₁ := by
    simp only [hG₁]
    exact continuous_const.mul (continuous_shape.comp (by fun_prop))
  have remote₁ : α ^ 2 * h ^ 2 * ∫ s in (0 : ℝ)..s0, (1 - s) * G₁ s ^ 2 ≤
      α ^ 2 * S ^ 2 * δ ^ 2 * (exp (-128) / (64 * π)) :=
    remote_of_shape depth layer (by norm_num) inside (fun x _ => shape₁ x) (far_le R16)
  -- the image part
  have point₂ : ∀ s ∈ Icc (0 : ℝ) 1, |G s - G₁ s| ≤ |S| * exp (-(h / δ) ^ 2 / 4) := by
    intro s hs
    set x := h * (1 - s) / δ with hx
    have x0 : 0 ≤ x := by
      have : 0 ≤ 1 - s := by linarith [hs.2]
      positivity
    have xR : x ≤ h / δ := by
      rw [hx, div_le_div_iff_of_pos_right layer]
      nlinarith [hs.1]
    have back : 1 - δ / h * x = s := by
      rw [hx]
      field_simp
      ring
    have b := near x ⟨x0, xR⟩
    rw [back, ← shape₁ x, back] at b
    have v0 : 0 ≤ h / δ - x / 2 := by linarith
    have mono : exp (-(h / δ - x / 2) ^ 2) ≤ exp (-(h / δ) ^ 2 / 4) := by
      apply exp_le_exp.mpr
      have : (h / δ) / 2 ≤ h / δ - x / 2 := by linarith
      nlinarith
    exact b.trans (mul_le_mul_of_nonneg_left ((erfc_le_exp v0).trans mono) (abs_nonneg S))
  have pointwise : ∀ s ∈ Icc (0 : ℝ) s0,
      (1 - s) * G s ^ 2 ≤ 2 * ((1 - s) * G₁ s ^ 2) + 2 * (S ^ 2 * E) := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans s0mem.2⟩
    have b := point₂ s hs1
    have sq : (G s - G₁ s) ^ 2 ≤ S ^ 2 * E := by
      have := pow_le_pow_left₀ (abs_nonneg _) b 2
      rw [sq_abs, mul_pow, sq_abs, ← exp_nat_mul] at this
      have e : ((2 : ℕ) : ℝ) * (-(h / δ) ^ 2 / 4) = -(h / δ) ^ 2 / 2 := by push_cast; ring
      rw [e] at this
      exact this
    have w0 : 0 ≤ 1 - s := by linarith [hs1.2]
    have w1 : 1 - s ≤ 1 := by linarith [hs1.1]
    have split : G s ^ 2 ≤ 2 * G₁ s ^ 2 + 2 * (G s - G₁ s) ^ 2 := by
      nlinarith [sq_nonneg (G s - 2 * G₁ s)]
    have E0 : 0 ≤ S ^ 2 * E := by positivity
    have g2 := sq_nonneg (G s - G₁ s)
    nlinarith [mul_le_mul_of_nonneg_left split w0, mul_le_mul_of_nonneg_left sq w0]
  by_cases hint : IntervalIntegrable (fun s => (1 - s) * G s ^ 2) MeasureTheory.volume 0 s0
  · have int₁ : IntervalIntegrable (fun s => 2 * ((1 - s) * G₁ s ^ 2) + 2 * (S ^ 2 * E))
        MeasureTheory.volume 0 s0 :=
      (by fun_prop : Continuous fun s =>
        2 * ((1 - s) * G₁ s ^ 2) + 2 * (S ^ 2 * E)).intervalIntegrable _ _
    have mono := intervalIntegral.integral_mono_on s0mem.1 hint int₁ pointwise
    have m1 : IntervalIntegrable (fun s => (1 - s) * G₁ s ^ 2) MeasureTheory.volume 0 s0 :=
      (by fun_prop : Continuous fun s => (1 - s) * G₁ s ^ 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (m1.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at mono
    have decay := slab_decay R16
    have hδ : h ^ 2 = (h / δ) ^ 2 * δ ^ 2 := by field_simp
    have image : α ^ 2 * h ^ 2 * (s0 * (2 * (S ^ 2 * E))) ≤
        2 * (α ^ 2 * S ^ 2 * δ ^ 2 * (256 * exp (-128))) := by
      have whole : α ^ 2 * h ^ 2 * (S ^ 2 * E) =
          α ^ 2 * S ^ 2 * δ ^ 2 * ((h / δ) ^ 2 * exp (-(h / δ) ^ 2 / 2)) := by
        rw [hE, hδ]
        ring
      have small : α ^ 2 * h ^ 2 * (S ^ 2 * E) ≤ α ^ 2 * S ^ 2 * δ ^ 2 * (256 * exp (-128)) := by
        rw [whole]
        exact mul_le_mul_of_nonneg_left decay (by positivity)
      have E0 : 0 ≤ α ^ 2 * h ^ 2 * (S ^ 2 * E) := by positivity
      have : α ^ 2 * h ^ 2 * (s0 * (2 * (S ^ 2 * E))) = 2 * s0 * (α ^ 2 * h ^ 2 * (S ^ 2 * E)) := by
        ring
      rw [this]
      nlinarith [s0mem.1, s0mem.2]
    have tail : exp (-128) / (64 * π) ≤ exp (-128) := by
      rw [div_le_iff₀ (by positivity)]
      have := exp_pos (-128 : ℝ)
      nlinarith [pi_gt_three]
    have A0 : 0 ≤ α ^ 2 * h ^ 2 := by positivity
    have scaled := mul_le_mul_of_nonneg_left mono A0
    have r1 : α ^ 2 * S ^ 2 * δ ^ 2 * (exp (-128) / (64 * π)) ≤
        α ^ 2 * S ^ 2 * δ ^ 2 * exp (-128) := mul_le_mul_of_nonneg_left tail (by positivity)
    nlinarith [remote₁, image, r1, scaled]
  · rw [intervalIntegral.integral_undef hint, mul_zero]
    exact bound0

/-! ### The kinetic main bound and the cell -/

section Main

variable (p : Point) (k : Frequency)
variable {T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface kSmall κ g : ℝ}

/-- **The kinetic main bound of a slab slice.** The kinetic layer rows on `[0, 16]`
(`KineticLayerRows`), a tail word `T ≥ 4096 exp (-128)` and a relaxation of the step shape
`γ = erfc (· / 2)` at the cell's words give the main bound of share `d (1 + θ)` and coefficient
`K` at every slab slice: the same rows as the exactly self-similar slice of
`kinetic_mainBound_of_relaxation`. -/
theorem kinetic_mainBound_of_relaxation_slab
    (rows : KineticLayerRows p k 16 T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface
      kSmall κ g)
    (word : 4096 * exp (-128) ≤ T) (relax : RelaxationBound shape 16 a b kRelax)
    {f : L2} (slice : SharpSliceSlab p f δ₁ S₁) :
    MainBound p k f (d * (1 + θ)) K := by
  obtain ⟨G, δ, S, ae, layer, below, scaled, near⟩ := slice
  have depth := p.2.depth
  have hρ := p.2.density
  have inside : δ * 16 ≤ p.1.depth :=
    (mul_le_mul_of_nonneg_right below (by norm_num)).trans rows.inside
  have R16 : 16 ≤ p.1.depth / δ := by rw [le_div_iff₀ layer]; linarith
  have penalty : b * δ ^ 2 ≤ d * kinematic p := by
    have square : δ ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ layer.le below 2
    have row : b * δ₁ ^ 2 ≤ d * kinematic p := by
      unfold kinematic
      rw [mul_div_assoc', le_div_iff₀ p.2.density]
      linarith [rows.penalty]
    exact (mul_le_mul_of_nonneg_left square rows.penaltyWord).trans row
  have amplitudes : S ^ 2 * δ ^ 2 ≤ S₁ ^ 2 * δ₁ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) scaled 2
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at this
    exact this
  have r0 := rows.remoteWord
  have e0 := exp_pos (-128 : ℝ)
  -- the remote row at the exact amplitude
  have big : windWave k ^ 2 * S ^ 2 * δ ^ 2 * (4096 * exp (-128)) ≤ r ^ 2 := by
    have l1 : windWave k ^ 2 * S ^ 2 * δ ^ 2 ≤ windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left amplitudes (sq_nonneg (windWave k))]
    have l2 := mul_le_mul_of_nonneg_right l1 (by positivity : (0 : ℝ) ≤ 4096 * exp (-128))
    have l3 := mul_le_mul_of_nonneg_left word
      (by positivity : (0 : ℝ) ≤ windWave k ^ 2 * S₁ ^ 2 * δ₁ ^ 2)
    linarith [rows.remote]
  -- the remote functional at `r / 2`
  have remote : windWave k ^ 2 * p.1.depth ^ 2 *
      ∫ s in (0 : ℝ)..(1 - δ / p.1.depth * 16), (1 - s) * G s ^ 2 ≤ (r / 2) ^ 2 := by
    refine (slab_remote_le depth layer inside near).trans ?_
    nlinarith [big]
  -- the relaxation defect at the exact amplitude
  set a' := |windWave k * S| * δ with ha'
  have a'0 : 0 ≤ a' := by positivity
  have defect : |a'| * exp (-64) * 16 ≤ r / 2 := by
    rw [abs_of_nonneg a'0]
    have sq : (a' * exp (-64) * 16) ^ 2 = 256 * (windWave k ^ 2 * S ^ 2 * δ ^ 2 * exp (-128)) := by
      rw [ha', mul_pow, mul_pow, mul_pow, sq_abs, mul_pow, ← exp_nat_mul]
      norm_num
      ring
    have le : (a' * exp (-64) * 16) ^ 2 ≤ (r / 2) ^ 2 := by
      rw [sq]
      nlinarith [big]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp le
  have a'le : |a'| ≤ |a| := by
    have amplitude : a' ≤ a := by
      calc a' = |windWave k| * (|S| * δ) := by rw [ha', abs_mul, mul_assoc]
        _ ≤ |windWave k| * (|S₁| * δ₁) := mul_le_mul_of_nonneg_left scaled (abs_nonneg _)
        _ = |windWave k * S₁| * δ₁ := by rw [abs_mul, mul_assoc]
        _ ≤ a := rows.amplitude
    rw [abs_of_nonneg a'0, abs_of_nonneg (a'0.trans amplitude)]
    exact amplitude
  -- the shape that carries the defect
  set γ' : ℝ → ℝ := fun x => if S = 0 then shape x else G (1 - δ / p.1.depth * x) / S with hγ'
  have shape' : ∀ x ∈ Icc (0 : ℝ) 16, G (1 - δ / p.1.depth * x) = S * γ' x := by
    intro x hx
    by_cases hS : S = 0
    · have b := near x ⟨hx.1, hx.2.trans R16⟩
      rw [hS, abs_zero, zero_mul, zero_mul, sub_zero] at b
      rw [hS, zero_mul]
      exact abs_nonpos_iff.mp b
    · simp only [hγ', if_neg hS]
      field_simp
  have close : ∀ x ∈ Icc (0 : ℝ) 16, |γ' x - shape x| ≤ exp (-64) := by
    intro x hx
    have e64 : erfc (p.1.depth / δ - x / 2) ≤ exp (-64) := by
      have v8 : (8 : ℝ) ≤ p.1.depth / δ - x / 2 := by linarith [hx.2]
      calc erfc (p.1.depth / δ - x / 2) ≤ erfc 8 := erfc_antitone v8
        _ ≤ exp (-(8 : ℝ) ^ 2) := erfc_le_exp (by norm_num)
        _ = exp (-64) := by norm_num
    by_cases hS : S = 0
    · simp only [hγ', if_pos hS, sub_self, abs_zero]
      exact (exp_pos _).le
    · simp only [hγ', if_neg hS]
      have b := near x ⟨hx.1, hx.2.trans R16⟩
      have hpos : 0 < |S| := abs_pos.mpr hS
      have e : G (1 - δ / p.1.depth * x) / S - shape x =
          (G (1 - δ / p.1.depth * x) - S * shape x) / S := by
        field_simp
      rw [e, abs_div, div_le_iff₀ hpos]
      calc _ ≤ |S| * erfc (p.1.depth / δ - x / 2) := b
        _ ≤ |S| * exp (-64) := mul_le_mul_of_nonneg_left e64 hpos.le
        _ = exp (-64) * |S| := mul_comm _ _
  have relax' : RelaxationBound γ' 16 a' b (kRelax + |a'| * exp (-64) * 16) :=
    relaxation_of_close (by norm_num) continuous_shape.continuousOn relax a'le rows.penaltyWord
      close
  -- the kinetic rows at the new words
  have words : kRelax + |a'| * exp (-64) * 16 + r / 2 ≤ kRelax + r := by linarith
  have main : 2 * (kRelax + |a'| * exp (-64) * 16 + r / 2) ≤ K := by linarith [rows.main]
  have kinetic : 4 * θ * p.1.density * (kRelax + |a'| * exp (-64) * 16 + r / 2) +
      2 * d * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
        θ * p.1.density * (2 + waveSquare k * p.1.depth ^ 2) * K := by
    have scale := mul_le_mul_of_nonneg_left words
      (by have := rows.ratio; positivity : (0 : ℝ) ≤ 4 * θ * p.1.density)
    linarith [rows.kinetic]
  exact mainBound_of_relaxation_kinetic p k ae rows.ratio layer (by norm_num) inside shape'
    remote (half_pos r0) le_rfl penalty rows.penaltyWord relax' main kinetic

/-- **The kinetic cell on the slab.** As `kinetic_cellPort_of_relaxation`, with slab slices on
`[0, 16]`, a tail word `T ≥ 4096 exp (-128)` and a relaxation of `γ = erfc (· / 2)`. -/
theorem kinetic_cellPort_of_relaxation_slab {t0 t1 : ℝ} {c : ℝ → DriftCoefficients}
    (duration : t1 - t0 = D)
    (rows : KineticLayerRows p k 16 T a b kRelax r d θ δ₁ S₁ e2 K D Tw J Cw s kJet kLift kSurface
      kSmall κ g)
    (word : 4096 * exp (-128) ≤ T) (relax : RelaxationBound shape 16 a b kRelax)
    (slices : ∀ᵐ t ∂timeMeasure t0 t1, SharpSliceSlab p (shear (c t)) δ₁ S₁)
    (jetWord : ∀ᵐ t ∂timeMeasure t0 t1, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure t0 t1, liftNorm p k (lift (c t)) ≤ Cw)
    (surfaceWord : ∀ᵐ t ∂timeMeasure t0 t1, |surface (c t)| ≤ s) :
    CellPort p k c t0 t1 (d * (1 + θ) + e2) κ g :=
  supplied_cellPort_of_checks p k duration rows.supplied
    (by
      filter_upwards [slices] with t slice
      exact kinetic_mainBound_of_relaxation_slab p k rows word relax slice)
    jetWord liftWord surfaceWord

end Main

end

end Navier.Semantics.DriftSlabKinetic

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftSlabKinetic.tail_word_ge_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.tail_word_ge_kinetic

/-- info: 'Navier.Semantics.DriftSlabKinetic.tailConstant_slab_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.tailConstant_slab_kinetic

/-- info: 'Navier.Semantics.DriftSlabKinetic.abs_integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.abs_integral_sq_le

/-- info: 'Navier.Semantics.DriftSlabKinetic.shearPair_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.shearPair_sub_le

/-- info: 'Navier.Semantics.DriftSlabKinetic.relaxation_of_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.relaxation_of_close

/-- info: 'Navier.Semantics.DriftSlabKinetic.slab_remote_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.slab_remote_le

/-- info: 'Navier.Semantics.DriftSlabKinetic.kinetic_mainBound_of_relaxation_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.kinetic_mainBound_of_relaxation_slab

/-- info: 'Navier.Semantics.DriftSlabKinetic.kinetic_cellPort_of_relaxation_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSlabKinetic.kinetic_cellPort_of_relaxation_slab
