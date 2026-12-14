import Max.Hypotheses.Electrostatics.SpanningSites
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! # Exceptional equilibria of three reflected pairs

Reflection cancels the total weight and both horizontal components on the
mirror plane. A balanced choice of heights makes the origin a zero of the
remaining scalar equation. Write `r i` for the distance to pair `i`.
Prescribe `t = r 2 / r 0` near one and solve a cubic for `b = r 2 / r 1`.
Subtracting squared distances then determines the planar coordinates
divided by `r 2 ^ 2` by a linear system. A quadratic recovers this common
scale. The identity between `t` and the physical distance ratio gives a
differentiable left inverse, certifying regularity of the arc.
-/

namespace Max.Hypotheses.Electrostatics.MirrorArc

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

abbrev Point := EuclideanSpace ℝ (Fin 3)

def sites (x y z : Fin 3 → ℝ) : Fin 3 ⊕ Fin 3 → Point :=
  Sum.elim (fun i => !₂[x i, y i, z i]) (fun i => !₂[x i, y i, -z i])

def signs : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![1, 1, -1] ![-1, -1, 1]

open Filter
open scoped Topology

/-- A branch of the n-th root near one. -/
private theorem root (n : ℕ) (hn : n ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 1 ∧ g 1 = 1 ∧ ∀ᶠ t in 𝓝 1, g t ^ n = t := by
  let f : ℝ → ℝ := fun t => t ^ n
  have hf : AnalyticAt ℝ f 1 := analyticAt_id.fun_pow _
  have hd : deriv f 1 ≠ 0 := by simp [f, hn]
  have h1 : f 1 = 1 := one_pow n
  refine ⟨hf.hasStrictDerivAt.localInverse _ _ _ hd, ?_, ?_, ?_⟩
  · simpa only [h1] using hf.analyticAt_localInverse hd
  · simpa only [h1] using (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  · simpa only [h1] using hf.hasStrictDerivAt.eventually_right_inverse hd

variable (x y z : Fin 3 → ℝ)

private def plane (u v : ℝ) : Point := !₂[u, v, 0]

private def radius (u v : ℝ) (i : Fin 3) : ℝ :=
  dist (plane u v) (sites x y z (.inl i))

private theorem radius_sq (u v : ℝ) (i : Fin 3) :
    radius x y z u v i ^ 2 = (u - x i) ^ 2 + (v - y i) ^ 2 + z i ^ 2 := by
  rw [radius, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  norm_num [plane, sites, Real.dist_eq, sq_abs]

private theorem radius_pos (pos : ∀ i, 0 < z i) (u v : ℝ) (i : Fin 3) :
    0 < radius x y z u v i := by
  apply dist_pos.mpr
  intro h
  exact (pos i).ne (congrArg (fun p : Point => p 2) h)

private theorem on_plane (pos : ∀ i, 0 < z i) (u v : ℝ)
    (eq : z 0 / radius x y z u v 0 ^ 3 + z 1 / radius x y z u v 1 ^ 3 =
      z 2 / radius x y z u v 2 ^ 3) :
    Exceptional (sites x y z) signs (plane u v) := by
  have lower (i : Fin 3) :
      dist (plane u v) (sites x y z (.inr i)) = radius x y z u v i := by
    apply (sq_eq_sq₀ dist_nonneg (radius_pos x y z pos u v i).le).mp
    rw [radius_sq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    norm_num [plane, sites, Real.dist_eq, sq_abs]
  have upper (i : Fin 3) :
      dist (plane u v) (sites x y z (.inl i)) = radius x y z u v i := rfl
  apply (exceptional_iff ..).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> apply dist_pos.mp
    · exact radius_pos x y z pos u v i
    · rw [lower]
      exact radius_pos x y z pos u v i
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_three, weight, upper, lower]
    norm_num [signs]
    ring
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_three, weight, upper, lower]
    ext j
    fin_cases j <;> norm_num [signs, sites]
    · ring
    · ring
    · linear_combination 2 * eq

private theorem realize (pos : ∀ i, 0 < z i) (u v t b : ℝ) (ht : 0 < t) (hb : 0 < b)
    (charge : z 0 * t ^ 3 + z 1 * b ^ 3 = z 2)
    (h0 : radius x y z u v 0 ^ 2 = radius x y z u v 2 ^ 2 / t ^ 2)
    (h1 : radius x y z u v 1 ^ 2 = radius x y z u v 2 ^ 2 / b ^ 2) :
    Exceptional (sites x y z) signs (plane u v) ∧
      radius x y z u v 2 / radius x y z u v 0 = t := by
  have hr := radius_pos x y z pos u v
  rw [← div_pow] at h0 h1
  have r0 := (sq_eq_sq₀ (hr 0).le (div_pos (hr 2) ht).le).mp h0
  have r1 := (sq_eq_sq₀ (hr 1).le (div_pos (hr 2) hb).le).mp h1
  constructor
  · apply on_plane x y z pos
    rw [r0, r1, div_pow, div_pow, div_div_eq_mul_div, div_div_eq_mul_div,
      ← add_div, charge]
  · rw [r0, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hr 2).ne']

/-- Express the second ratio as an analytic function of the first by
solving the scalar field equation on the mirror plane. -/
private theorem second_ratio (pos : ∀ i, 0 < z i) (balance : z 0 + z 1 = z 2) :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 1 ∧ b 1 = 1 ∧
      ∀ᶠ t in 𝓝 1, z 0 * t ^ 3 + z 1 * (b t) ^ 3 = z 2 := by
  obtain ⟨g, hg, hg1, hgpow⟩ := root 3 (by decide)
  let f : ℝ → ℝ := fun t => (z 2 - z 0 * t ^ 3) / z 1
  have hf : AnalyticAt ℝ f 1 :=
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul
      (analyticAt_id.fun_pow 3))).fun_div analyticAt_const (pos 1).ne'
  have hf1 : f 1 = 1 := by simp [f, ← balance, (pos 1).ne']
  refine ⟨g ∘ f, hg.comp_of_eq hf hf1, by simp [hf1, hg1], ?_⟩
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa only [hf1] using hf.continuousAt.tendsto
  filter_upwards [ht.eventually hgpow] with t he
  rw [Function.comp_apply, he]
  unfold f
  rw [mul_div_cancel₀ _ (pos 1).ne', add_sub_cancel]

/-- Solve the horizontal displacement equations for a point divided
by its squared distance to the last pair. -/
private theorem directions (e f g h : ℝ) (det : e * h ≠ g * f)
    (r s : ℝ → ℝ) (ar : AnalyticAt ℝ r 1) (as' : AnalyticAt ℝ s 1)
    (hr : r 1 = 0) (hs : s 1 = 0) :
    ∃ A B : ℝ → ℝ, AnalyticAt ℝ A 1 ∧ AnalyticAt ℝ B 1 ∧ A 1 = 0 ∧ B 1 = 0 ∧
      ∀ t, (e * A t + f * B t = r t) ∧ (g * A t + h * B t = s t) := by
  have hn := sub_ne_zero.mpr det
  refine ⟨fun t => (h * r t - f * s t) / (e * h - g * f),
    fun t => (e * s t - g * r t) / (e * h - g * f), ?_, ?_,
    by simp [hr, hs], by simp [hr, hs], ?_⟩
  · exact ((analyticAt_const.fun_mul ar).fun_sub
      (analyticAt_const.fun_mul as')).fun_div analyticAt_const hn
  · exact ((analyticAt_const.fun_mul as').fun_sub
      (analyticAt_const.fun_mul ar)).fun_div analyticAt_const hn
  · intro t
    constructor <;>
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hn] <;> ring

/-- The finite root of the quadratic for the common scale is analytic
even where the leading coefficient vanishes. -/
private theorem scale (R : ℝ) (a c : ℝ → ℝ)
    (aa : AnalyticAt ℝ a 1) (ac : AnalyticAt ℝ c 1) (ha : a 1 = 0) (hc : c 1 = 1) :
    ∃ d : ℝ → ℝ, AnalyticAt ℝ d 1 ∧ d 1 = R ∧
      ∀ᶠ t in 𝓝 1, a t * d t ^ 2 + R = c t * d t := by
  obtain ⟨g, hg, hg1, hgpow⟩ := root 2 (by decide)
  let Δ : ℝ → ℝ := fun t => c t ^ 2 - 4 * R * a t
  have ad : AnalyticAt ℝ Δ 1 := (ac.fun_pow 2).fun_sub (analyticAt_const.fun_mul aa)
  have hd : Δ 1 = 1 := by simp [Δ, ha, hc]
  have ht : Tendsto Δ (𝓝 1) (𝓝 1) := by simpa only [hd] using ad.continuousAt.tendsto
  have ah := ac.fun_add (hg.comp_of_eq ad hd)
  have hn : c 1 + (g ∘ Δ) 1 ≠ 0 := by norm_num [hc, hd, hg1]
  refine ⟨fun t => 2 * R / (c t + (g ∘ Δ) t), analyticAt_const.fun_div ah hn,
    by norm_num [hc, hd, hg1], ?_⟩
  filter_upwards [ht.eventually hgpow, ah.continuousAt.eventually_ne hn] with t hp hne
  change (g ∘ Δ) t ^ 2 = c t ^ 2 - 4 * R * a t at hp
  change c t + (g ∘ Δ) t ≠ 0 at hne
  field_simp
  linear_combination R * hp

private def offset (t : ℝ) : ℝ := (1 - 1 / t ^ 2) / 2

private theorem offset_analytic (f : ℝ → ℝ) (af : AnalyticAt ℝ f 1) (hf : f 1 = 1) :
    AnalyticAt ℝ (offset ∘ f) 1 := by
  exact (analyticAt_const.fun_sub (analyticAt_const.fun_div
    (af.fun_pow 2) (by simp [hf]))).fun_div analyticAt_const (by norm_num)

/-- Recover each of the three distances from the same quadratic
and one of the displacement equations. -/
private theorem distance_sq (A B d r : ℝ) (i : Fin 3)
    (sphere : x i ^ 2 + y i ^ 2 + z i ^ 2 = x 0 ^ 2 + y 0 ^ 2 + z 0 ^ 2)
    (quad : (A ^ 2 + B ^ 2) * d ^ 2 + (x 0 ^ 2 + y 0 ^ 2 + z 0 ^ 2) =
      (1 + 2 * (x 2 * A + y 2 * B)) * d)
    (disp : (x i - x 2) * A + (y i - y 2) * B = offset r) :
    radius x y z (d * A) (d * B) i ^ 2 = d / r ^ 2 := by
  rw [radius_sq]
  unfold offset at disp
  linear_combination sphere + quad - 2 * d * disp

private theorem analytic_plane (u v : ℝ → ℝ) (au : AnalyticAt ℝ u 1) (av : AnalyticAt ℝ v 1) :
    AnalyticAt ℝ (fun t => plane (u t) (v t)) 1 := by
  have h : (fun t => plane (u t) (v t)) =
      (fun t => u t • plane 1 0 + v t • plane 0 1) := by
    funext t
    ext j
    fin_cases j <;> norm_num [plane]
  rw [h]
  exact (au.fun_smul analyticAt_const).fun_add (av.fun_smul analyticAt_const)

/-- This ratio is a local parameter on the exceptional arc. -/
def ratio (p : Point) : ℝ :=
  dist p (sites x y z (.inl 2)) / dist p (sites x y z (.inl 0))

private theorem regular {γ : ℝ → Point} {t : ℝ} (aγ : AnalyticAt ℝ γ t)
    (he : Exceptional (sites x y z) signs (γ t)) (hinv : ratio x y z ∘ γ =ᶠ[𝓝 t] id) :
    deriv γ t ≠ 0 := by
  have ad (i : Fin 3) : DifferentiableAt ℝ (fun p => dist p (sites x y z (.inl i))) (γ t) :=
    differentiableAt_id.dist ℝ (differentiableAt_const _) (he.1.1 (.inl i))
  have ar : DifferentiableAt ℝ (ratio x y z) (γ t) := by
    unfold ratio
    simp only [div_eq_mul_inv]
    exact (ad 2).mul ((ad 0).inv (dist_ne_zero.mpr (he.1.1 (.inl 0))))
  have hd := (ar.hasFDerivAt.comp_hasDerivAt t aγ.differentiableAt.hasDerivAt).deriv
  intro h
  rw [hinv.deriv_eq, deriv_id, h, map_zero] at hd
  exact one_ne_zero hd

/-- Three reflected pairs on a common sphere with balanced heights and
noncollinear projections admit a regular analytic exceptional arc through the origin. Its parameter
is the ratio of two physical distances, hence the arc is locally injective. -/
theorem arc (pos : ∀ i, 0 < z i) (balance : z 0 + z 1 = z 2)
    (sphere : ∀ i, x i ^ 2 + y i ^ 2 + z i ^ 2 = x 0 ^ 2 + y 0 ^ 2 + z 0 ^ 2)
    (area : (x 1 - x 0) * (y 2 - y 0) ≠ (x 2 - x 0) * (y 1 - y 0)) :
    ∃ γ : ℝ → Point, γ 1 = 0 ∧ ∀ᶠ t in 𝓝 1,
      AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
      Exceptional (sites x y z) signs (γ t) ∧ ratio x y z (γ t) = t := by
  obtain ⟨b, ab, hb, charge⟩ := second_ratio z pos balance
  have det : (x 0 - x 2) * (y 1 - y 2) ≠ (x 1 - x 2) * (y 0 - y 2) := by
    intro he
    apply area
    linear_combination he
  obtain ⟨A, B, aA, aB, hA, hB, disp⟩ := directions _ _ _ _ det _ _
    (offset_analytic id analyticAt_id rfl) (offset_analytic b ab hb)
    (by simp [offset]) (by simp [offset, hb])
  let R := x 0 ^ 2 + y 0 ^ 2 + z 0 ^ 2
  let a : ℝ → ℝ := fun t => A t ^ 2 + B t ^ 2
  let c : ℝ → ℝ := fun t => 1 + 2 * (x 2 * A t + y 2 * B t)
  have aa : AnalyticAt ℝ a 1 := (aA.fun_pow 2).fun_add (aB.fun_pow 2)
  have ac : AnalyticAt ℝ c 1 := analyticAt_const.fun_add (analyticAt_const.fun_mul
    ((analyticAt_const.fun_mul aA).fun_add (analyticAt_const.fun_mul aB)))
  obtain ⟨d, ad, _, quad⟩ := scale R a c aa ac (by simp [a, hA, hB]) (by simp [c, hA, hB])
  let γ : ℝ → Point := fun t => plane (d t * A t) (d t * B t)
  have aγ : AnalyticAt ℝ γ 1 := analytic_plane _ _ (ad.fun_mul aA) (ad.fun_mul aB)
  have hγ : ∀ᶠ t in 𝓝 1, Exceptional (sites x y z) signs (γ t) ∧ ratio x y z (γ t) = t := by
    have bp : 0 < b 1 := by rw [hb]; norm_num
    filter_upwards [charge, quad, lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      ab.continuousAt.eventually (lt_mem_nhds bp)] with t ht hq tp btp
    have last := distance_sq x y z (A t) (B t) (d t) 1 2 (sphere 2) hq (by simp [offset])
    rw [one_pow, div_one] at last
    apply realize x y z pos _ _ t (b t) tp btp ht <;> rw [last]
    · exact distance_sq x y z _ _ _ _ 0 (sphere 0) hq (disp t).1
    · exact distance_sq x y z _ _ _ _ 1 (sphere 1) hq (disp t).2
  refine ⟨γ, ?_, ?_⟩
  · ext j
    fin_cases j <;> simp [γ, plane, hA, hB]
  · filter_upwards [aγ.eventually_analyticAt, hγ, hγ.eventually_nhds] with t at' he hn
    exact ⟨at', regular x y z at' he.1 (hn.mono fun _ h => h.2), he⟩

theorem infinite (pos : ∀ i, 0 < z i) (balance : z 0 + z 1 = z 2)
    (sphere : ∀ i, x i ^ 2 + y i ^ 2 + z i ^ 2 = x 0 ^ 2 + y 0 ^ 2 + z 0 ^ 2)
    (area : (x 1 - x 0) * (y 2 - y 0) ≠ (x 2 - x 0) * (y 1 - y 0)) :
    Set.Infinite {p | Exceptional (sites x y z) signs p} := by
  obtain ⟨γ, _, hγ⟩ := arc x y z pos balance sphere area
  apply Set.Infinite.of_image (ratio x y z)
  apply infinite_of_mem_nhds (1 : ℝ)
  exact hγ.mono fun t h => ⟨γ t, h.2.2⟩

end
end Max.Hypotheses.Electrostatics.MirrorArc
