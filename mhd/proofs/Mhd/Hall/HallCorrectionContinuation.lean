import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Continuation for a quadratic correction

Scale only the constant term. The admissible parameters form a compact
subset of the unit interval. At any parameter below one the solution is
interior, so a nonsingular derivative lets us increase the parameter.
Only the diagonal of the preconditioned quadratic term needs a bound.
-/

namespace Mhd.HallMidpoint

open Filter Set Metric
open scoped Topology

private theorem continue_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : E → E) (f : E) {r : ℝ} (hr : 0 < r)
    (hG : Continuous G) (hzero : G 0 = 0)
    (hopen : ∀ x, ‖x‖ ≤ r → map G (𝓝 x) = 𝓝 (G x))
    (hinterior : ∀ (s : ℝ) x, 0 ≤ s → s < 1 → ‖x‖ ≤ r → G x = s • f → ‖x‖ < r) :
    ∃ e, ‖e‖ ≤ r ∧ G e = f := by
  letI := FiniteDimensional.proper ℝ E
  let S := G '' closedBall 0 r
  let u : ℝ → E := fun s ↦ s • f
  have hu : Continuous u := continuous_id.smul continuous_const
  have hc : IsCompact (Icc (0 : ℝ) 1 ∩ u ⁻¹' S) :=
    isCompact_Icc.inter_right (((isCompact_closedBall _ _).image hG).isClosed.preimage hu)
  have hne : (Icc (0 : ℝ) 1 ∩ u ⁻¹' S).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 0, mem_closedBall_self hr.le, by simp [u, hzero]⟩
  obtain ⟨s, ⟨hs, x, hx, he⟩, hmax⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  rw [mem_closedBall, dist_zero_right] at hx
  rcases hs.2.eq_or_lt with h | h
  · exact ⟨x, hx, by simpa only [u, h, one_smul] using he⟩
  have hi : x ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    exact hinterior s x hs.1 h hx he
  have hS : S ∈ 𝓝 (u s) := by
    rw [← he, ← hopen x hx]
    exact image_mem_map (closedBall_mem_nhds_of_mem hi)
  obtain ⟨t, ht, ht'⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioc_mem_nhdsGT h) (mem_nhdsWithin_of_mem_nhds (hu.continuousAt hS)))
  exact False.elim (ht.1.not_ge (hmax (show t ∈ Icc (0 : ℝ) 1 ∩ u ⁻¹' S from
    ⟨⟨hs.1.trans ht.1.le, ht.2⟩, ht'⟩)))

/-- Bound the preconditioned map at every point of the ball, with the
constant term scaled by a nonnegative continuation parameter. -/
theorem quadratic_correction_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : AddGroupNorm E) (hX : ∀ (a : ℝ) x, X (a • x) = |a| * X x)
    (L R : Module.End ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (f : E)
    {t η ε b r s : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ b)
    (hf : X (R f) ≤ η) (hL : ∀ x, X (x - R (L x)) ≤ ε * X x)
    (hB : ∀ x, X (R (B x x)) ≤ b * X x ^ 2) (hs : 0 ≤ s) (x : E) (hx : X x ≤ r) :
    X (s • -(R f) + (x - R (L x)) + t • R (B x x)) ≤ s * η + ε * r + |t| * b * r ^ 2 := by
  letI : NormedAddCommGroup E := X.toNormedAddCommGroup
  letI : NormedSpace ℝ E := { norm_smul_le := fun a x ↦ (hX a x).le }
  rw [mul_assoc |t|]
  calc
    ‖s • -(R f) + (x - R (L x)) + t • R (B x x)‖ ≤
        ‖s • -(R f)‖ + ‖x - R (L x)‖ + ‖t • R (B x x)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ s * η + ε * r + |t| * (b * r ^ 2) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs, norm_neg]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf hs)
        ((hL x).trans (mul_le_mul_of_nonneg_left hx hε)))
        (mul_le_mul_of_nonneg_left ((hB x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (show 0 ≤ X x from norm_nonneg x) hx 2) hb)) (abs_nonneg _))

/-- A finite-dimensional quadratic equation with a verified radius and
nonsingular linearizations throughout that radius has a solution inside it. -/
theorem quadratic_correction_exists {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (X : AddGroupNorm E)
    (hX : ∀ (a : ℝ) x, X (a • x) = |a| * X x)
    (L R : Module.End ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (f : E)
    {t η ε b r : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hb : 0 ≤ b)
    (hf : X (R f) ≤ η) (hL : ∀ x, X (x - R (L x)) ≤ ε * X x)
    (hB : ∀ x, X (R (B x x)) ≤ b * X x ^ 2)
    (hlt : ε < 1) (hself : η + ε * r + |t| * b * r ^ 2 ≤ r)
    (hreg : ∀ x, X x ≤ r → ∀ d, L d - t • (B x d + B d x) = 0 → d = 0) :
    ∃ x, X x ≤ r ∧ f + (L x - t • B x x) = 0 := by
  letI : NormedAddCommGroup E := X.toNormedAddCommGroup
  letI : NormedSpace ℝ E := { norm_smul_le := fun a x ↦ (hX a x).le }
  letI := FiniteDimensional.complete ℝ E
  have hRL : Function.Injective (R.comp L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have he : ‖d - R (L d)‖ ≤ ε * ‖d‖ := hL d
    rw [← LinearMap.comp_apply, hd, sub_zero] at he
    exact norm_le_zero_iff.mp (by nlinarith only [he, hlt])
  have hR : Function.Injective R := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hRL y
    exact ⟨L x, hx⟩
  by_cases hz : f = 0
  · exact ⟨0, show ‖(0 : E)‖ ≤ r by simp [hr.le], by simp [hz]⟩
  have hη : 0 < η := lt_of_lt_of_le (norm_pos_iff.mpr (show R f ≠ 0 from
    fun h ↦ hz (hR (h.trans (map_zero R).symm)))) hf
  let G : E → E := fun x ↦ L x - t • B x x
  let C := B.toContinuousBilinearMap
  let D := LinearMap.toContinuousLinearMap L
  have hG : Continuous G := D.continuous.sub
    ((C.continuous.clm_apply continuous_id).const_smul t)
  have hopen (x : E) (hx : ‖x‖ ≤ r) : map G (𝓝 x) = 𝓝 (G x) := by
    have hd := D.hasStrictFDerivAt.sub
      ((C.hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id (𝕜 := ℝ) x)).const_smul t)
    apply hd.map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact hreg x hx
  have hi (s : ℝ) (x : E) (hs : 0 ≤ s) (hs' : s < 1) (hx : ‖x‖ ≤ r)
      (he : G x = s • -f) : ‖x‖ < r := by
    have heq : x = s • -(R f) + (x - R (L x)) + t • R (B x x) := by
      have hp := congrArg R he
      simp only [G, map_sub, map_smul, map_neg] at hp
      rw [← hp]
      abel
    calc
      ‖x‖ = ‖s • -(R f) + (x - R (L x)) + t • R (B x x)‖ := congrArg norm heq
      _ ≤ s * η + ε * r + |t| * b * r ^ 2 :=
        quadratic_correction_bound X hX L R B f hε hb hf hL hB hs x hx
      _ < r := by linarith only [mul_lt_mul_of_pos_right hs' hη, hself]
  obtain ⟨x, hx, he⟩ := continue_segment G (-f) hr hG (by simp [G]) hopen hi
  exact ⟨x, hx, by change f + G x = 0; rw [he, add_neg_cancel]⟩

/-- info: 'Mhd.HallMidpoint.quadratic_correction_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_correction_exists

end Mhd.HallMidpoint
