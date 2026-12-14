import Mhd.Hall.HallCurrentStress
import Mhd.Hall.HallFrozenStencil
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A residual tube for a native Hall orbit

Time is normalized to the unit interval. The defect is measured in density
coordinates, so its size already includes the time scaling of the rate.
The exact orbit remains on its initial affine curl sector. On that sector
only the comparison field enters the one-sided growth test.

For any integer `n > g ≥ 0`, multiplying the regularized error norm by
`(1 - g t / n)^n` gives a rational bound. A primitive for the defect
envelope can account for its time profile. The bound requires no division
by the error or the step length. Conservation of the density norm then
supplies a finite growth bound for uniqueness of any two exact orbits.
-/

namespace Mhd.HallTemporalTube

open Set NativeHallGuide HallMidpoint HallCurrentStress
open HallTerminalObservation (nativeSize)
open HallAdjoint (dot)
open HallAdjoint.Periodic (pair)

variable {Site : Type*} [Fintype Site] {m : Grid Site} {k : Site → ℝ}
  {h g δ ρ : ℝ} {x p v : ℝ → Density Site}

/-- Every linear functional annihilating curls is constant along the orbit.
Equivalently, the entire displacement of the exact orbit is a curl. -/
theorem displacement_mem_range
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ x s q) ((h • rate m k (x t)) q) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    x t - x 0 ∈ LinearMap.range (curl m) := by
  let V := LinearMap.range (curl m)
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P := (W.projection V hW.symm).toContinuousLinearMap
  have hP (u : Density Site) : P u = 0 ↔ u ∈ V :=
    Submodule.projection_apply_eq_zero_iff hW.symm
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (P ∘ x) 0 s := by
    have dx : HasDerivAt x (h • rate m k (x s)) s := hasDerivAt_pi.mpr (hx s hs)
    exact (P.hasFDerivAt.comp_hasDerivAt s dx).congr_deriv
      ((hP _).mpr (V.smul_mem h (rate_in_range m k (x s))))
  rw [← hP, map_sub, sub_eq_zero]
  exact constant_of_has_deriv_right_zero (f := P ∘ x)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht

/-- Differentiate the Euclidean sum of squares in the sampling coordinates.
The product space norm on triples need not be Euclidean. -/
theorem density_sq_deriv {t : ℝ} {u : ℝ → Density Site} {w : Density Site}
    (hu : ∀ q, HasDerivAt (fun s ↦ u s q) (w q) t) :
    HasDerivAt (fun s ↦ densityL2 (u s) ^ 2) (2 * pair (u t) w) t := by
  have hd (q : Site) :
      HasDerivAt (fun s ↦ dot (u s q) (u s q)) (2 * dot (u t q) (w q)) t := by
    have hx : HasDerivAt (fun s ↦ (u s q).1) (w q).1 t := by
      simpa using (hu q).hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun s ↦ (u s q).2.1) (w q).2.1 t := by
      simpa using (hu q).hasFDerivAt.snd.fst.hasDerivAt
    have hz : HasDerivAt (fun s ↦ (u s q).2.2) (w q).2.2 t := by
      simpa using (hu q).hasFDerivAt.snd.snd.hasDerivAt
    exact (((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)).congr_deriv (by unfold dot; ring)
  simp only [densityL2_sq, pair, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun q _ ↦ hd q

/-- The nonlinear difference tested against the actual displacement needs
only the directional work at the comparator, even for large errors. -/
theorem rate_difference_work (m : Grid Site) (k : Site → ℝ) (a b : Density Site) :
    metricPair m (a - b) (rate m k a - rate m k b) =
      metricPair m (a - b) (bilinearRate m k b (a - b)) := by
  rw [bilinearRate_skew, bilinearRate_self]
  simpa only [show constant (Site := Site) 0 = 0 from rfl, add_zero] using
    difference_work m k 0 a b

/-- The factor is one half of the measured stress, with the time scale
included. The direction need only be divergence free. -/
theorem work_of_currentDifferenceBound {b d : Density Site} {D : Fin 3 → Fin 3 → ℝ}
    (hh : 0 ≤ h) (hD : CurrentDifferenceBound m k b D)
    (hcap : h * currentStressCap m D / 2 ≤ g) (hd : divergence m d = 0) :
    h * metricPair m d (bilinearRate m k b d) ≤ g * nativeSize m d ^ 2 := by
  rw [bilinearRate_skew, bilinearRate_self]
  have hw := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (rate_work_le hD hd)) hh
  linarith only [hw, mul_le_mul_of_nonneg_right hcap (sq_nonneg (nativeSize m d))]

private theorem tangent_work {a b w : Density Site}
    (hw : h * metricPair m (a - b) (bilinearRate m k b (a - b)) ≤
      g * nativeSize m (a - b) ^ 2)
    (hd : densityL2 (w - h • rate m k b) ≤ δ) :
    pair (a - b) (h • rate m k a - w) ≤
      g * densityL2 (a - b) ^ 2 + δ * densityL2 (a - b) := by
  have hcs := (neg_le_abs _).trans (abs_metricPair_le m (a - b) (w - h • rate m k b))
  have hpair : metricPair m (a - b) (h • rate m k a - w) ≤
      g * nativeSize m (a - b) ^ 2 +
        nativeSize m (a - b) * nativeSize m (w - h • rate m k b) := by
    rw [show h • rate m k a - w =
        h • (rate m k a - rate m k b) - (w - h • rate m k b) by rw [smul_sub]; abel,
      metricPair_sub_right, metricPair_smul_right, rate_difference_work, sub_eq_add_neg]
    exact add_le_add hw hcs
  apply le_of_mul_le_mul_left _ m.volume_pos
  refine hpair.trans ?_
  rw [nativeSize_eq_densityL2, nativeSize_eq_densityL2, mul_pow, Real.sq_sqrt m.volume_pos.le]
  have hsq := Real.sq_sqrt m.volume_pos.le
  calc
    _ = m.volume * (g * densityL2 (a - b) ^ 2 +
          densityL2 (w - h • rate m k b) * densityL2 (a - b)) := by
      linear_combination densityL2 (w - h • rate m k b) * densityL2 (a - b) * hsq
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))) m.volume_pos.le

/-- Regularization handles zeros of the norm. The weight can be any
nonnegative differentiable function satisfying the backward inequality.
Its product with the defect envelope is paid for by a primitive. -/
private theorem weighted_norm_le
    {N A G R W W' F F' : ℝ → ℝ}
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ N t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ N s ^ 2) (2 * A t) t)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ G t * N t ^ 2 + R t * N t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G t)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ R t)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt W (W' t) t)
    (hw0 : W 0 = 1) (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ W t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, W' t + W t * G t ≤ 0)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, W t * R t ≤ F' t)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    W u * N u ≤ N 0 + (F u - F 0) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let L (t : ℝ) := Real.sqrt (N t ^ 2 + ε ^ 2)
  have hL (t : ℝ) : 0 < L t := Real.sqrt_pos.mpr (by positivity)
  have hsq (t : ℝ) : L t ^ 2 = N t ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hge (t : ℝ) : N t ≤ L t :=
    le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg ε)) (hL t).le
  let B (t : ℝ) := W t * L t - F t
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt B (W' t * L t + W t * (2 * A t / (2 * L t)) - F' t) t := by
    have dL : HasDerivAt L (2 * A t / (2 * L t)) t :=
      ((hd t ht).add_const (ε ^ 2)).sqrt (show N t ^ 2 + ε ^ 2 ≠ 0 by positivity)
    exact ((hW t ht).mul dL).sub (hF t ht)
  have hanti : AntitoneOn B (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hi := interior_subset ht
    rw [(hB t hi).deriv, sub_nonpos]
    have dL : 2 * A t / (2 * L t) ≤ G t * L t + R t := by
      rw [div_le_iff₀ (mul_pos (by norm_num) (hL t))]
      have h₁ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hN t hi) (hge t) 2) (hG t hi)
      have h₂ := mul_le_mul_of_nonneg_left (hge t) (hR t hi)
      linarith only [hA t hi, h₁, h₂]
    linarith only [mul_le_mul_of_nonneg_left dL (hw t hi),
      mul_nonpos_of_nonpos_of_nonneg (hg t hi) (hL t).le, hf t hi]
  have h0 : 0 ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hlo : L 0 ≤ N 0 + ε := by
    apply le_of_sq_le_sq _ (add_nonneg (hN 0 h0) hε.le)
    rw [hsq]
    nlinarith only [mul_nonneg (hN 0 h0) hε.le]
  have hbound := hanti h0 hu hu.1
  dsimp only [B] at hbound
  rw [hw0, one_mul] at hbound
  linarith only [hbound, hlo, mul_le_mul_of_nonneg_left (hge u) (hw u hu)]

/-- A time-dependent directional bound is sufficient. Both the weight and
the cumulative defect budget may be chosen polynomially. -/
theorem weighted_tube {G R W W' F F' : ℝ → ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ x s q) ((h • rate m k (x t)) q) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ p s q) (v t q) t)
    (hcurl : ∀ t ∈ Icc (0 : ℝ) 1, p t - x 0 ∈ LinearMap.range (curl m))
    (hwork : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ LinearMap.range (curl m),
      h * metricPair m d (bilinearRate m k (p t) d) ≤ G t * nativeSize m d ^ 2)
    (hdef : ∀ t ∈ Icc (0 : ℝ) 1, densityL2 (v t - h • rate m k (p t)) ≤ R t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G t)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt W (W' t) t)
    (hw0 : W 0 = 1) (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ W t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, W' t + W t * G t ≤ 0)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, W t * R t ≤ F' t)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    W u * densityL2 (x u - p u) ≤ densityL2 (x 0 - p 0) + (F u - F 0) := by
  refine weighted_norm_le (N := fun t ↦ densityL2 (x t - p t))
    (A := fun t ↦ pair (x t - p t) (h • rate m k (x t) - v t))
    (fun _ _ ↦ Real.sqrt_nonneg _) ?_ ?_ hG
    (fun t ht ↦ (Real.sqrt_nonneg _).trans (hdef t ht)) hW hw0 hw hg hF hf u hu
  · intro t ht
    exact density_sq_deriv (u := fun s ↦ x s - p s) (w := h • rate m k (x t) - v t)
      (fun q ↦ (hx t ht q).sub (hp t ht q))
  · intro t ht
    have he := (LinearMap.range (curl m)).sub_mem (displacement_mem_range hx t ht) (hcurl t ht)
    rw [sub_sub_sub_cancel_right] at he
    exact tangent_work (hwork t ht _ he) (hdef t ht)

section Rational

variable (hg : 0 ≤ g) {n : ℕ} (hgn : g < (n : ℝ)) (hg1 : g < 1)
  (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ x s q) ((h • rate m k (x t)) q) t)
  (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ p s q) (v t q) t)
  (hinit : densityL2 (x 0 - p 0) ≤ ρ)
  (hcurl : ∀ t ∈ Icc (0 : ℝ) 1, p t - x 0 ∈ LinearMap.range (curl m))
  (hwork : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ LinearMap.range (curl m),
    h * metricPair m d (bilinearRate m k (p t) d) ≤ g * nativeSize m d ^ 2)

include hg hx hp hinit hcurl hwork

include hgn

/-- A polynomial weight of degree `n` works for every nonnegative growth
bound strictly less than `n`. This changes the scalar estimate only.
Neither the comparison path nor the time slab is subdivided. -/
theorem tube_le_pow {R F : ℝ → ℝ}
    (hdef : ∀ t ∈ Icc (0 : ℝ) 1, densityL2 (v t - h • rate m k (p t)) ≤ R t)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (R t) t)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    densityL2 (x u - p u) ≤ (ρ + (F u - F 0)) / (1 - g / n * u) ^ n := by
  have hn : 0 < (n : ℝ) := hg.trans_lt hgn
  have hn' : n ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hn)
  have hr := div_nonneg hg hn.le
  let w (t : ℝ) := 1 - g / n * t
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < w t :=
    sub_pos.mpr ((mul_le_of_le_one_right hr ht.2).trans_lt ((div_lt_one hn).mpr hgn))
  have hle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t ≤ 1 := sub_le_self _ (mul_nonneg hr ht.1)
  rw [le_div_iff₀ (pow_pos (hpos u hu) n), mul_comm]
  refine (weighted_tube (G := fun _ ↦ g) (W := fun s ↦ w s ^ n)
    (W' := fun s ↦ -(w s ^ (n - 1) * g))
    hx hp hcurl hwork hdef (fun _ _ ↦ hg) ?_ (by simp [w])
    (fun t ht ↦ (pow_pos (hpos t ht) n).le) ?_ hF ?_ u hu).trans (add_le_add hinit le_rfl)
  · intro t _
    have dw : HasDerivAt w (-(g / n)) t := by
      simpa [w] using ((hasDerivAt_id t).const_mul (g / n)).const_sub (1 : ℝ)
    exact (dw.fun_pow n).congr_deriv (by field_simp)
  · intro t ht
    have hpow : w t ^ n ≤ w t ^ (n - 1) := by
      calc
        _ = w t ^ (n - 1) * w t := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn')]
        _ ≤ _ := mul_le_of_le_one_right (pow_nonneg (hpos t ht).le _) (hle t ht)
    linarith only [mul_le_mul_of_nonneg_right hpow hg]
  · intro t ht
    exact mul_le_of_le_one_left ((Real.sqrt_nonneg _).trans (hdef t ht))
      (pow_le_one₀ (hpos t ht).le (hle t ht))

/-- Uniform defect estimate with a freely chosen polynomial degree. -/
theorem endpoint_le_pow
    (hdef : ∀ t ∈ Icc (0 : ℝ) 1, densityL2 (v t - h • rate m k (p t)) ≤ δ) :
    densityL2 (x 1 - p 1) ≤ (ρ + δ) / (1 - g / n) ^ n := by
  have hd (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ δ * s) δ t := by
    simpa using (hasDerivAt_id t).const_mul δ
  simpa using tube_le_pow hg hgn hx hp hinit hcurl hwork (R := fun _ ↦ δ) hdef hd 1
    (right_mem_Icc.mpr zero_le_one)

omit hgn
include hg1

/-- A primitive of the residual envelope controls the entire orbit. -/
theorem tube_le {R F : ℝ → ℝ}
    (hdef : ∀ t ∈ Icc (0 : ℝ) 1, densityL2 (v t - h • rate m k (p t)) ≤ R t)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (R t) t)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    densityL2 (x u - p u) ≤ (ρ + (F u - F 0)) / (1 - g * u) := by
  simpa using tube_le_pow (n := 1) hg (by simpa using hg1) hx hp hinit hcurl hwork hdef hF u hu

/-- Uniform defect bound on the normalized step. The incoming error may
be nonzero as long as the fields share the initial affine curl sector. -/
theorem endpoint_le
    (hdef : ∀ t ∈ Icc (0 : ℝ) 1, densityL2 (v t - h • rate m k (p t)) ≤ δ) :
    densityL2 (x 1 - p 1) ≤ (ρ + δ) / (1 - g) := by
  simpa using endpoint_le_pow (n := 1) hg (by simpa using hg1) hx hp hinit hcurl hwork hdef

/-- Matching the initial tangent allows a linearly growing defect envelope
whose total cost is half of its maximum. -/
theorem endpoint_le_linear
    (hdef : ∀ t ∈ Icc (0 : ℝ) 1, densityL2 (v t - h • rate m k (p t)) ≤ t * δ) :
    densityL2 (x 1 - p 1) ≤ (ρ + δ / 2) / (1 - g) := by
  have hd (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ s ^ 2 * δ / 2) (t * δ) t :=
    (((hasDerivAt_pow 2 t).mul_const δ).div_const (2 : ℝ)).congr_deriv (by norm_num; ring)
  simpa using tube_le hg hg1 hx hp hinit hcurl hwork (R := fun t ↦ t * δ) hdef hd 1
    (right_mem_Icc.mpr zero_le_one)

end Rational

/-- The signed native Hall rate does no work on the orbit. -/
theorem orbit_densityL2
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ x s q) ((h • rate m k (x t)) q) t)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    densityL2 (x u) = densityL2 (x 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ densityL2 (x s) ^ 2) 0 t := by
    refine (density_sq_deriv (u := x) (w := h • rate m k (x t)) (hx t ht)).congr_deriv ?_
    have he := bilinearRate_skew m k (x t) (x t) (x t)
    rw [bilinearRate_self] at he
    have hz : metricPair m (x t) (rate m k (x t)) = 0 := by linarith only [he]
    have hw : metricPair m (x t) (h • rate m k (x t)) = 0 := by
      rw [metricPair_smul_right, hz, mul_zero]
    rw [metricPair] at hw
    rw [(mul_eq_zero.mp hw).resolve_left m.volume_pos.ne', mul_zero]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  exact constant_of_has_deriv_right_zero (f := fun s ↦ densityL2 (x s) ^ 2)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (mem_Icc_of_Ico ht)).hasDerivWithinAt) u hu

/-- A crude finite stencil bound suffices for exact orbit uniqueness.
There is no restriction on the step, the coefficient or the grid spacing.
This says nothing about uniqueness of implicit midpoint roots. -/
theorem orbit_eq
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ x s q) ((h • rate m k (x t)) q) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s ↦ p s q) ((h • rate m k (p t)) q) t)
    (hinit : x 0 = p 0) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    x u = p u := by
  let K := ∑ q, |k q|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk (q : Site) : |k q| ≤ K :=
    Finset.single_le_sum (f := fun i ↦ |k i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
  let G := |h| * (K * frozenCurlSq m * densityL2 (p 0))
  have hG : 0 ≤ G := mul_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hK (frozenCurlSq_nonneg m)) (Real.sqrt_nonneg _))
  obtain ⟨n, hn⟩ := exists_nat_gt G
  have hwork (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (d : Density Site)
      (_ : d ∈ LinearMap.range (curl m)) :
      h * metricPair m d (bilinearRate m k (p t) d) ≤ G * nativeSize m d ^ 2 := by
    have hb := frozen_bilinear_le m k hK hk (p t) d
    rw [orbit_densityL2 hp t ht] at hb
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_metricPair_le m d _).trans
      (mul_le_mul_of_nonneg_left hb (nativeSize_nonneg m d))) (abs_nonneg h)).trans_eq ?_
    unfold G
    ring
  have hz : densityL2 (0 : Density Site) = 0 := by simp [densityL2, pair, dot]
  have he := tube_le_pow hG hn hx (v := fun t ↦ h • rate m k (p t)) hp
    (ρ := 0) (by rw [hinit, sub_self, hz])
    (fun t ht ↦ by rw [hinit]; exact displacement_mem_range hp t ht) hwork
    (R := fun _ ↦ 0) (F := fun _ ↦ 0) (fun _ _ ↦ by rw [sub_self, hz])
    (fun t _ ↦ hasDerivAt_const t (0 : ℝ)) u hu
  have hzero : densityL2 (x u - p u) = 0 :=
    le_antisymm (by simpa using he) (Real.sqrt_nonneg _)
  apply sub_eq_zero.mp
  rw [← nativeSize_eq_zero_iff m, nativeSize_eq_densityL2, hzero, mul_zero]

/-- info: 'Mhd.HallTemporalTube.displacement_mem_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms displacement_mem_range

/-- info: 'Mhd.HallTemporalTube.density_sq_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_sq_deriv

/-- info: 'Mhd.HallTemporalTube.rate_difference_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_difference_work

/-- info: 'Mhd.HallTemporalTube.work_of_currentDifferenceBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms work_of_currentDifferenceBound

/-- info: 'Mhd.HallTemporalTube.weighted_tube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_tube

/-- info: 'Mhd.HallTemporalTube.tube_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tube_le_pow

/-- info: 'Mhd.HallTemporalTube.endpoint_le_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_le_pow

/-- info: 'Mhd.HallTemporalTube.tube_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tube_le

/-- info: 'Mhd.HallTemporalTube.endpoint_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_le

/-- info: 'Mhd.HallTemporalTube.endpoint_le_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_le_linear

/-- info: 'Mhd.HallTemporalTube.orbit_densityL2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbit_densityL2

/-- info: 'Mhd.HallTemporalTube.orbit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbit_eq

end Mhd.HallTemporalTube
