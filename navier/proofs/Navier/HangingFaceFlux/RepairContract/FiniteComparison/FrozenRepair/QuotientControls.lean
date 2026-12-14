import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-! Controls for the abstract hypotheses of the empty-layout quotient. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair

noncomputable section

namespace ProjectionControl

abbrev Field := EuclideanSpace ℝ (Fin 4)

def axis (i : Fin 4) : Field := EuclideanSpace.single i 1

def traceLift : Field := axis 0 + axis 2

def oldLift : Field := traceLift + axis 1

def old : Submodule ℝ Field := ℝ ∙ oldLift

def fresh : Submodule ℝ Field := ℝ ∙ traceLift ⊔ ℝ ∙ axis 1

def frozen : Submodule ℝ Field := ℝ ∙ axis 1

def exterior : Field →ₗ[ℝ] ℝ × ℝ :=
  (PiLp.projₗ 2 (fun _ : Fin 4 => ℝ) 2).prod (PiLp.projₗ 2 (fun _ : Fin 4 => ℝ) 3)

def target : (ℝ × ℝ) →ₗ[ℝ] Field := (LinearMap.snd ℝ ℝ ℝ).smulRight (axis 3)

def anchor (ε : ℝ) : (ℝ × ℝ) →ₗ[ℝ] Field :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (axis 1 + ε • axis 3) + target

def offset (ε : ℝ) (d : ℝ × ℝ) : Field := (d.1 * ε + d.2) • axis 3

/-- The old and fresh spaces have the same exterior image. Freezing the exterior in the
fresh space leaves exactly the frozen directions. Coordinates 0 and 1 are the parent. -/
theorem layout :
    old ⊔ frozen = fresh ∧ fresh ⊓ exterior.ker = frozen ∧
      old.map exterior = fresh.map exterior := by
  have hsum : old ⊔ frozen = fresh := by
    apply le_antisymm
    · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_) le_sup_right
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self traceLift)
        (Submodule.mem_span_singleton_self (axis 1))
    · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_) le_sup_right
      have hold : oldLift ∈ old ⊔ frozen :=
        (show old ≤ old ⊔ frozen from le_sup_left) (Submodule.mem_span_singleton_self oldLift)
      have hfrozen : axis 1 ∈ old ⊔ frozen :=
        (show frozen ≤ old ⊔ frozen from le_sup_right) (Submodule.mem_span_singleton_self (axis 1))
      simpa only [oldLift, add_sub_cancel_right] using (old ⊔ frozen).sub_mem hold hfrozen
  have hfreeze : frozen ≤ exterior.ker := by
    rw [frozen, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext <;> norm_num [exterior, axis, Fin.ext_iff]
  refine ⟨hsum, le_antisymm ?_ (le_inf le_sup_right hfreeze), ?_⟩
  · rintro x ⟨hx, hzero⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hext : exterior v = 0 := LinearMap.mem_ker.mp (hfreeze hv)
    have hc := LinearMap.mem_ker.mp hzero
    rw [map_add, hext, add_zero] at hc
    have h := congrArg Prod.fst hc
    have hc0 : c = 0 := by
      norm_num [exterior, traceLift, axis, Fin.ext_iff] at h
      exact h
    simpa only [hc0, zero_smul, zero_add] using (show v ∈ frozen from hv)
  · have hm : frozen.map exterior = ⊥ := by
      apply eq_bot_iff.mpr
      rwa [Submodule.map_le_iff_le_comap, Submodule.comap_bot]
    rw [← hsum, Submodule.map_sup, hm, sup_bot_eq]

private theorem inner_axis (i j : Fin 4) :
    inner ℝ (axis i) (axis j) = if i = j then 1 else 0 := by
  rw [axis, EuclideanSpace.inner_single_left]
  simp [axis]

@[local simp] private theorem norm_axis (i : Fin 4) : ‖axis i‖ = 1 := by simp [axis]

theorem target_orthogonal (d : ℝ × ℝ) : target d ∈ frozenᗮ := by
  rw [frozen, Submodule.mem_orthogonal_singleton_iff_inner_left]
  norm_num [target, real_inner_smul_left, inner_axis, Fin.ext_iff]

private theorem identifies {Z : Submodule ℝ Field} {a q t : Field} (feasible : t - a ∈ Z)
    (stationary : q - t ∈ Zᗮ) : affineMinimizer Z a q = t := by
  have hr : q - a - (t - a) ∈ Zᗮ := by rwa [sub_sub_sub_cancel_right]
  rw [affineMinimizer, Z.eq_starProjection_of_mem_orthogonal feasible hr]
  abel

/-- The three fields are certified by feasibility and stationarity for a common anchor and
target. The frozen projection uses the exact old optimum as its anchor. -/
theorem solutions (ε : ℝ) (d : ℝ × ℝ) :
    affineMinimizer old (anchor ε d) (target d) = anchor ε d - (d.1 / 3) • oldLift ∧
    affineMinimizer fresh (anchor ε d) (target d) = offset ε d ∧
    affineMinimizer frozen (affineMinimizer old (anchor ε d) (target d)) (target d) =
      offset ε d - (d.1 / 3) • traceLift := by
  have hOld : affineMinimizer old (anchor ε d) (target d) =
      anchor ε d - (d.1 / 3) • oldLift := by
    apply identifies
    · rw [show anchor ε d - (d.1 / 3) • oldLift - anchor ε d = -(d.1 / 3) • oldLift by module]
      exact old.smul_mem _ (Submodule.mem_span_singleton_self oldLift)
    · rw [old, Submodule.mem_orthogonal_singleton_iff_inner_left]
      norm_num [target, anchor, oldLift, traceLift, inner_sub_left, inner_add_left, inner_add_right,
        real_inner_smul_left, inner_axis, Fin.ext_iff]
      ring
  refine ⟨hOld, ?_, ?_⟩
  · apply identifies
    · rw [show offset ε d - anchor ε d = -d.1 • axis 1 by simp [offset, anchor, target]; module]
      exact (show frozen ≤ fresh from le_sup_right)
        (frozen.smul_mem _ (Submodule.mem_span_singleton_self (axis 1)))
    · rw [fresh, ← Submodule.inf_orthogonal, Submodule.mem_inf]
      constructor <;> rw [Submodule.mem_orthogonal_singleton_iff_inner_left] <;>
        norm_num [target, offset, traceLift, inner_sub_left, inner_add_right,
          real_inner_smul_left, inner_axis, Fin.ext_iff]
  · rw [hOld]
    apply identifies
    · rw [show offset ε d - (d.1 / 3) • traceLift - (anchor ε d - (d.1 / 3) • oldLift) =
        -(2 * d.1 / 3) • axis 1 by simp [offset, anchor, target, oldLift]; module]
      exact frozen.smul_mem _ (Submodule.mem_span_singleton_self (axis 1))
    · rw [frozen, Submodule.mem_orthogonal_singleton_iff_inner_left]
      norm_num [target, offset, traceLift, inner_sub_left, inner_add_left, real_inner_smul_left, inner_axis, Fin.ext_iff]

theorem gap_and_residual_squares (ε : ℝ) (d : ℝ × ℝ) :
    let gap := frozenGapMap old fresh frozen (anchor ε) target d
    minimumError fresh (anchor ε d) (target d) ^ 2 = d.1 ^ 2 * ε ^ 2 ∧
      ‖gap‖ ^ 2 = 2 * d.1 ^ 2 / 9 ∧
      (gap 0) ^ 2 + (gap 1) ^ 2 = d.1 ^ 2 / 9 ∧
      (gap 2) ^ 2 + (gap 3) ^ 2 = d.1 ^ 2 / 9 := by
  obtain ⟨_, hG, hF⟩ := solutions ε d
  have hres : target d - offset ε d = -(d.1 * ε) • axis 3 := by simp [target, offset]; module
  dsimp only
  rw [minimumError, hG, hres, frozenGapMap_apply, hG, hF, sub_sub_cancel]
  have htrace : ‖traceLift‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, traceLift]
    simp only [inner_add_left, inner_add_right, inner_axis]
    norm_num [Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_axis, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, htrace]
    ring
  · change ((d.1 / 3) * (axis 0 0 + axis 2 0)) ^ 2 +
      ((d.1 / 3) * (axis 0 1 + axis 2 1)) ^ 2 = _
    norm_num [axis, Fin.ext_iff]
    ring
  · change ((d.1 / 3) * (axis 0 2 + axis 2 2)) ^ 2 +
      ((d.1 / 3) * (axis 0 3 + axis 2 3)) ^ 2 = _
    norm_num [axis, Fin.ext_iff]
    ring

/-- For positive parameters, zero fresh error reproduces the target in all three spaces,
including nonzero targets along the second data axis. -/
theorem reproduction {ε : ℝ} (hε : 0 < ε) (d : ℝ × ℝ)
    (h : minimumError fresh (anchor ε d) (target d) = 0) :
    affineMinimizer old (anchor ε d) (target d) = target d ∧
      affineMinimizer fresh (anchor ε d) (target d) = target d ∧
      affineMinimizer frozen (affineMinimizer old (anchor ε d) (target d)) (target d) = target d := by
  have hz := (gap_and_residual_squares ε d).1
  rw [h, zero_pow two_ne_zero] at hz
  have hd : d.1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz.symm).resolve_right (pow_ne_zero _ hε.ne'))
  have hdata : anchor ε d = target d := by simp [anchor, hd]
  simp [hdata, affineMinimizer]

theorem kernel_inclusion {ε : ℝ} (hε : 0 < ε) :
    LinearMap.ker (freshResidualMap fresh (anchor ε) target) ≤
      LinearMap.ker (frozenGapMap old fresh frozen (anchor ε) target) := by
  apply (ker_freshResidual_le_ker_frozenGap_iff (old := old) (fresh := fresh) (frozen := frozen) _ _).mpr
  intro d h
  obtain ⟨_, hG, hF⟩ := reproduction hε d h
  exact hG.trans hF.symm

/-- Every proposed uniform constant fails on a positive fresh error, even with the exterior
image, exact stationarity and reproduction fixed as in this family. -/
theorem no_uniform_gap_bound (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ d : ℝ × ℝ,
      0 < minimumError fresh (anchor ε d) (target d) ∧
      C ^ 2 * minimumError fresh (anchor ε d) (target d) ^ 2 <
        ‖frozenGapMap old fresh frozen (anchor ε) target d‖ ^ 2 := by
  have hpos : 0 < 3 * (C ^ 2 + 1) := by positivity
  let ε : ℝ := 1 / (3 * (C ^ 2 + 1))
  have hε : 0 < ε := by positivity
  let d : ℝ × ℝ := (1, 0)
  obtain ⟨hres, hgap, _, _⟩ := gap_and_residual_squares ε d
  norm_num [d] at hres hgap
  refine ⟨ε, hε, d, ?_, ?_⟩
  · have h := sq_pos_iff.mp (hres ▸ sq_pos_of_pos hε)
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  · rw [hres, hgap]
    dsimp [ε]
    rw [div_pow, one_pow, mul_one_div, div_lt_iff₀ (pow_pos hpos 2)]
    nlinarith only [sq_nonneg (C ^ 2), sq_nonneg C]

end ProjectionControl

/-- The scalar local and total equations use the same forcing. A growing exterior
Gram entry can suppress a growing local dual norm. -/
theorem scalar_schur_suppression {r : ℝ} (hr : 1 ≤ r) :
    let sG : ℝ := 1
    let sOut := r ^ 4
    let ell := r
    let xLocal := ell
    let xFull := ell / (sG + sOut)
    0 < sG ∧ 0 < sOut ∧ sG * xLocal = ell ∧ (sG + sOut) * xFull = ell ∧
      sG * xLocal ^ 2 = r ^ 2 ∧ (sG + sOut) * xFull ^ 2 = r ^ 2 / (1 + r ^ 4) ∧
      (sG + sOut) * xFull ^ 2 = sG * xFull ^ 2 + sOut * xFull ^ 2 ∧
      (sG + sOut) * xFull ^ 2 ≤ 1 / r ^ 2 := by
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ht : 0 < 1 + r ^ 4 := by positivity
  have henergy : (1 + r ^ 4) * (r / (1 + r ^ 4)) ^ 2 = r ^ 2 / (1 + r ^ 4) := by field_simp
  dsimp only
  refine ⟨zero_lt_one, by positivity, one_mul _, by field_simp, one_mul _, henergy, add_mul _ _ _, ?_⟩
  rw [henergy, div_le_div_iff₀ ht (pow_pos hr' 2)]
  nlinarith

/-- An arbitrarily large local squared dual norm can coexist with a positive total
response energy below any given positive threshold. -/
theorem scalar_schur_arbitrary_suppression (L δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 1 ≤ r ∧ L < r ^ 2 ∧ 0 < r ^ 2 / (1 + r ^ 4) ∧ r ^ 2 / (1 + r ^ 4) < δ := by
  let r := 1 + |L| + 1 / δ
  have hrecip : 0 < 1 / δ := by positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith [abs_nonneg L]
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hL : L < r := by dsimp [r]; linarith [le_abs_self L]
  have hδr : 1 / δ < r := by dsimp [r]; linarith [abs_nonneg L]
  have hrsq : r ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  refine ⟨r, hr, hL.trans_le hrsq, by positivity, ?_⟩
  obtain ⟨_, _, _, _, _, hfull, _, hbound⟩ := scalar_schur_suppression hr
  apply (hfull ▸ hbound).trans_lt
  rw [div_lt_iff₀ (pow_pos hr' 2), mul_comm δ]
  exact ((div_lt_iff₀ hδ).mp hδr).trans_le (mul_le_mul_of_nonneg_right hrsq hδ.le)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair
