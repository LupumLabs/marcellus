import Mathlib
import Max.Hypotheses.PolyMax.Offplane.Hessian
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Scale
import Max.Hypotheses.PolyMax.Offplane.Three.Line

/-! # The charge map of two marked negative sites (scratch)

Abstract injectivity lemmas and the bridge from the potential of sites in a plane, with two
marked negative sites k, l and every other charge positive, to the charge map
F = (α, β) on a half-plane. See `reports/Design.txt` and `reports/Chart.txt` beside this file.

What it proves (claims of `reports/Chart.txt`, all labelled Lean there and found sound by the
reviewer in `reports/ChartCheck.txt`):

- 1a `grad_injOn_of_strictConcave`: the derivative of a strictly concave function is injective
  on its convex domain (the open statement `GradInjOnOfStrictConcave` of `Maxima/Sheets/Stmt`
  is the special case on `ℝ × ℝ`).
- 1b `injOn_of_support_pairing` (Lemma A) and its corollaries `injOn_of_support_inner`,
  `injOn_of_support`.
- 1c `elevated_concave`: `(la / u₁ ^ 2 + lb / u₂ ^ 2 + lc) ^ (-1 / 2)` is concave on the open
  positive quadrant (the open statement `ElevatedConcave` of `Maxima/Sheets/Stmt`).
- 2 the bridge: `equilibrium_iff` (i), `crest_iff_region` (ii), `pot_fderiv`, `hessian_eq` (iii),
  `fderiv_charge_injective` (iii'), `charge_injOn` and `crest_subsingleton` (iv), `one_sided` (v,
  the statement T1 "M ≤ 1 for one-sided configurations" conditional on (GK)), and
  `support_of_concave` ((U) ⇒ (GK) given a concave Q on the image of the chart).

Axioms of the main theorems: `propext`, `Classical.choice`, `Quot.sound`.

Written by the Lean agent of round two of the attack on M ≤ m in the fifteenth session
(`Chart.lean` of `/Volumes/helio-clytie/scratch/max/tmp/max.EqVEivMQ`, namespace
`Max.Hypotheses.PolyMax.Offplane.Chart`), reviewed in `max.DM8sVN6I`. Moved here with the
namespace changed. The old namespace sat inside `Offplane`, so the change forced
`open Offplane.Line` for `open Line` and the prefix `Offplane.` on the library names `fold`
(in `region` and `region_open`), `frame` (in `perp_zero`, `place_surj`), `side` (in `one_sided`),
`Twin.Count.apart` and `Twin.Count.apart_side`. Statements and proofs are otherwise unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart

open Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function concave on a convex set s that has the derivative P' at a point x of s lies
below its tangent plane at x at every point y of s. -/
theorem concave_le_tangent {s : Set E} {P : E → ℝ} {P' : E →L[ℝ] ℝ} {x y : E}
    (hc : ConcaveOn ℝ s P) (hx : x ∈ s) (hy : y ∈ s) (hP : HasFDerivAt P P' x) :
    P y - P x ≤ P' (y - x) := by
  set g : ℝ → ℝ := fun t => P (x + t • (y - x)) with hg
  have line : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hd : HasDerivAt g (P' (y - x)) 0 := by
    have hP0 : HasFDerivAt P P' (x + (0 : ℝ) • (y - x)) := by simpa using hP
    exact hP0.comp_hasDerivAt (0 : ℝ) line
  have slope : ∀ t ∈ Ioo (0 : ℝ) 1, P y - P x ≤ (g t - g 0) / t := by
    intro t ⟨t0, t1⟩
    have conc := hc.2 hx hy (by linarith : (0 : ℝ) ≤ 1 - t) t0.le (by ring)
    have pt : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [pt, smul_eq_mul, smul_eq_mul] at conc
    rw [le_div_iff₀ t0]
    simp only [hg, zero_smul, add_zero]
    linarith
  have tend : Tendsto (fun t => (g t - g 0) / t) (𝓝[>] 0) (𝓝 (P' (y - x))) := by
    have h := hd.tendsto_slope_zero_right
    simpa [div_eq_inv_mul, zero_add] using h
  refine ge_of_tendsto tend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact slope t ht

/-- A function strictly concave on a convex set s that has the derivative P' at a point x of
s lies strictly below its tangent plane at x at every other point y of s. -/
theorem strictConcave_lt_tangent {s : Set E} {P : E → ℝ} {P' : E →L[ℝ] ℝ} {x y : E}
    (hc : StrictConcaveOn ℝ s P) (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y)
    (hP : HasFDerivAt P P' x) : P y - P x < P' (y - x) := by
  set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hm
  have mid : P m - P x ≤ P' (m - x) :=
    concave_le_tangent hc.concaveOn hx (hc.1 hx hy (by norm_num) (by norm_num) (by norm_num))
      hP
  have strict := hc.2 hx hy ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have dm : m - x = (1 / 2 : ℝ) • (y - x) := by
    rw [hm, smul_sub]
    module
  rw [dm, map_smul, smul_eq_mul] at mid
  rw [smul_eq_mul, smul_eq_mul] at strict
  linarith

/-- Let s be a convex set of a real normed space and P a function strictly concave on s with
the derivative P' u at each point u of s. Then P' is injective on s. -/
theorem grad_injOn_of_strictConcave {s : Set E} {P : E → ℝ} {P' : E → (E →L[ℝ] ℝ)}
    (hP : ∀ u ∈ s, HasFDerivAt P (P' u) u) (hc : StrictConcaveOn ℝ s P) :
    Set.InjOn P' s := by
  intro x hx y hy e
  by_contra ne
  have h1 := strictConcave_lt_tangent hc hx hy ne (hP x hx)
  have h2 := strictConcave_lt_tangent hc hy hx (Ne.symm ne) (hP y hy)
  rw [e] at h1
  have : P' y (y - x) + P' y (x - y) = 0 := by
    rw [← map_add, sub_add_sub_cancel, sub_self, map_zero]
  linarith

end Tangent

section Support

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Lemma A for a pairing. Let K be an open set of a real normed space E, B a continuous
bilinear pairing of G and H that is nondegenerate on the right (a vector of H paired to zero
with every vector of G is zero), and P : E → ℝ, F : E → G, u : E → H maps with derivatives
P' x, F' x, u' x at each point x of K. Suppose u is injective on K; at each x of K the
critical relation P' x v = B (F x) (u' x v) holds for all v, and F' x is surjective; and the
support inequality P y - B (F x) (u y) ≤ P x - B (F x) (u x) holds for all x, y of K. Then
F is injective on K. -/
theorem injOn_of_support_pairing {K : Set E} (opn : IsOpen K) (B : G →L[ℝ] H →L[ℝ] ℝ)
    (nondeg : ∀ d : H, (∀ w : G, B w d = 0) → d = 0)
    {P : E → ℝ} {F : E → G} {u : E → H} {P' : E → (E →L[ℝ] ℝ)} {F' : E → (E →L[ℝ] G)}
    {u' : E → (E →L[ℝ] H)}
    (hP : ∀ x ∈ K, HasFDerivAt P (P' x) x) (hF : ∀ x ∈ K, HasFDerivAt F (F' x) x)
    (hu : ∀ x ∈ K, HasFDerivAt u (u' x) x) (inj : InjOn u K)
    (crit : ∀ x ∈ K, ∀ v, P' x v = B (F x) (u' x v))
    (surj : ∀ x ∈ K, Function.Surjective (F' x))
    (support : ∀ x ∈ K, ∀ y ∈ K, P y - B (F x) (u y) ≤ P x - B (F x) (u x)) :
    InjOn F K := by
  intro x₁ h₁ x₂ h₂ e
  set g : E → ℝ := fun x => (P x - B (F x) (u x)) - (P x₂ - B (F x) (u x₂)) with hg
  have nonneg : ∀ x ∈ K, 0 ≤ g x := fun x hx => by
    have := support x hx x₂ h₂
    simp only [hg]
    linarith
  have top : g x₁ ≤ 0 := by
    have := support x₂ h₂ x₁ h₁
    simp only [hg, e]
    linarith
  have hmin : IsLocalMin g x₁ := by
    filter_upwards [opn.mem_nhds h₁] with x hx
    linarith [nonneg x hx]
  have hdiff : HasFDerivAt g ((P' x₁ - (B.precompR E (F x₁) (u' x₁) +
      B.precompL E (F' x₁) (u x₁))) - (0 - (B.precompR E (F x₁) 0 +
        B.precompL E (F' x₁) (u x₂)))) x₁ :=
    ((hP x₁ h₁).sub (B.hasFDerivAt_of_bilinear (hF x₁ h₁) (hu x₁ h₁))).sub
      ((hasFDerivAt_const (P x₂) x₁).sub
        (B.hasFDerivAt_of_bilinear (hF x₁ h₁) (hasFDerivAt_const (u x₂) x₁)))
  have zero := hmin.hasFDerivAt_eq_zero hdiff
  have pair : ∀ v, B (F' x₁ v) (u x₂ - u x₁) = 0 := fun v => by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) zero
    simp [crit x₁ h₁] at h
    rw [map_sub]
    linarith
  have d0 : u x₂ - u x₁ = 0 := nondeg _ fun w => by
    obtain ⟨v, rfl⟩ := surj x₁ h₁ w
    exact pair v
  exact inj h₁ h₂ (sub_eq_zero.mp d0).symm

end Support

section Inner

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

/-- Lemma A for an inner product. Let K be an open set of a real normed space E, G a real
inner product space, and P : E → ℝ, F, u : E → G maps with derivatives P' x, F' x, u' x at
each point x of K. Suppose u is injective on K; at each x of K the critical relation
P' x v = ⟪F x, u' x v⟫ holds for all v, and F' x is surjective; and the support inequality
P y − ⟪F x, u y⟫ ≤ P x − ⟪F x, u x⟫ holds for all x, y of K. Then F is injective on K. -/
theorem injOn_of_support_inner {K : Set E} (opn : IsOpen K) {P : E → ℝ} {F u : E → G}
    {P' : E → (E →L[ℝ] ℝ)} {F' u' : E → (E →L[ℝ] G)}
    (hP : ∀ x ∈ K, HasFDerivAt P (P' x) x) (hF : ∀ x ∈ K, HasFDerivAt F (F' x) x)
    (hu : ∀ x ∈ K, HasFDerivAt u (u' x) x) (inj : InjOn u K)
    (crit : ∀ x ∈ K, ∀ v, P' x v = ⟪F x, u' x v⟫)
    (surj : ∀ x ∈ K, Function.Surjective (F' x))
    (support : ∀ x ∈ K, ∀ y ∈ K, P y - ⟪F x, u y⟫ ≤ P x - ⟪F x, u x⟫) :
    InjOn F K :=
  injOn_of_support_pairing opn (innerSL ℝ) (fun d h => inner_self_eq_zero.mp (h d)) hP hF hu
    inj crit surj support

end Inner

end Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart

open Set

set_option autoImplicit false

/-- For positive c and d, d² ≤ (2/3) d³/c + (1/3) c², the inequality of the arithmetic and
geometric means for d, d and c. -/
private theorem amgm {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    d ^ 2 ≤ 2 / 3 * (d ^ 3 / c) + 1 / 3 * c ^ 2 := by
  have e : 2 / 3 * (d ^ 3 / c) + 1 / 3 * c ^ 2 - d ^ 2 = (d - c) ^ 2 * (2 * d + c) / (3 * c) := by
    field_simp
    ring
  have : 0 ≤ (d - c) ^ 2 * (2 * d + c) / (3 * c) := by positivity
  linarith

/-- For l ≥ 0 and positive w, z, r, T:
l/z² ≤ (2/3)(l w/z³)(r/T) + (1/3)(l/w²)(T/r)². -/
private theorem term {l w z r T : ℝ} (hl : 0 ≤ l) (hw : 0 < w) (hz : 0 < z) (hr : 0 < r)
    (hT : 0 < T) :
    l / z ^ 2 ≤ 2 / 3 * (l * w / z ^ 3) * (r / T) + 1 / 3 * (l / w ^ 2) * (T / r) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (amgm (div_pos hT hw) (div_pos hr hz))
    (div_nonneg hl (sq_nonneg r))
  have e1 : l / r ^ 2 * (r / z) ^ 2 = l / z ^ 2 := by
    field_simp
  have e2 : l / r ^ 2 * (2 / 3 * ((r / z) ^ 3 / (T / w)) + 1 / 3 * (T / w) ^ 2) =
      2 / 3 * (l * w / z ^ 3) * (r / T) + 1 / 3 * (l / w ^ 2) * (T / r) ^ 2 := by
    field_simp
  rwa [e1, e2] at h

/-- The power mean of order −2 lies below its tangent planes. For nonnegative la, lb, lc of
positive sum and positive z₁, z₂, w₁, w₂, with S(u) = la/u₁² + lb/u₂² + lc:
S(w)^(−1/2) ≤ (la w₁/z₁³ + lb w₂/z₂³ + lc) / (S(z) √S(z)). -/
theorem mean_le_tangent {la lb lc z₁ z₂ w₁ w₂ : ℝ} (ha : 0 ≤ la) (hb : 0 ≤ lb) (hc : 0 ≤ lc)
    (h : 0 < la + lb + lc) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (la / w₁ ^ 2 + lb / w₂ ^ 2 + lc) ^ (-(1 / 2 : ℝ)) ≤
      (la * w₁ / z₁ ^ 3 + lb * w₂ / z₂ ^ 3 + lc) /
        ((la / z₁ ^ 2 + lb / z₂ ^ 2 + lc) * Real.sqrt (la / z₁ ^ 2 + lb / z₂ ^ 2 + lc)) := by
  set s := la / w₁ ^ 2 + lb / w₂ ^ 2 + lc with hs
  set r := la / z₁ ^ 2 + lb / z₂ ^ 2 + lc with hr
  set T := la * w₁ / z₁ ^ 3 + lb * w₂ / z₂ ^ 3 + lc with hT
  -- positivity of the three sums: some coefficient is positive
  have pos3 : ∀ {A B C : ℝ}, 0 < A → 0 < B → 0 < C → 0 < la * A + lb * B + lc * C := by
    intro A B C hA hB hC
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' hA
      nlinarith [mul_nonneg hb hB.le, mul_nonneg hc hC.le]
    rcases hb.lt_or_eq with hb' | hb'
    · have := mul_pos hb' hB
      nlinarith [mul_nonneg ha hA.le, mul_nonneg hc hC.le]
    · have hc' : 0 < lc := by linarith
      have := mul_pos hc' hC
      nlinarith [mul_nonneg ha hA.le, mul_nonneg hb hB.le]
  have s0 : 0 < s := by
    have := pos3 (A := 1 / w₁ ^ 2) (B := 1 / w₂ ^ 2) (C := 1) (by positivity) (by positivity)
      one_pos
    rw [hs]
    simpa [div_eq_mul_inv] using this
  have r0 : 0 < r := by
    have := pos3 (A := 1 / z₁ ^ 2) (B := 1 / z₂ ^ 2) (C := 1) (by positivity) (by positivity)
      one_pos
    rw [hr]
    simpa [div_eq_mul_inv] using this
  have T0 : 0 < T := by
    have := pos3 (A := w₁ / z₁ ^ 3) (B := w₂ / z₂ ^ 3) (C := 1) (by positivity) (by positivity)
      one_pos
    rw [hT]
    simpa [mul_div_assoc] using this
  -- the inequality of Hölder r³ ≤ T² s, term by term
  have t1 := term (r := r) (T := T) ha hw₁ hz₁ r0 T0
  have t2 := term (r := r) (T := T) hb hw₂ hz₂ r0 T0
  have t3 := term (l := lc) (w := 1) (z := 1) (r := r) (T := T) hc one_pos one_pos r0 T0
  simp only [one_pow, div_one, mul_one] at t3
  have sum : r ≤ 2 / 3 * (r / T) * T + 1 / 3 * (T / r) ^ 2 * s := by
    rw [hr, hs, hT] at *
    nlinarith [t1, t2, t3]
  have rT : r / T * T = r := div_mul_cancel₀ r T0.ne'
  have le1 : r ≤ (T / r) ^ 2 * s := by nlinarith [rT]
  have holder : r ^ 2 * r ≤ T ^ 2 * s := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at le1
    linarith
  -- take square roots
  have root : r * Real.sqrt r ≤ T * Real.sqrt s := by
    have h := Real.sqrt_le_sqrt holder
    rwa [Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq r0.le,
      Real.sqrt_sq T0.le] at h
  rw [Real.rpow_neg s0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
    div_le_div_iff₀ (Real.sqrt_pos.mpr s0) (mul_pos r0 (Real.sqrt_pos.mpr r0)), one_mul]
  exact root

/-- At z itself the tangent plane of `mean_le_tangent` takes the value S(z)^(−1/2). -/
theorem mean_eq_tangent {la lb lc z₁ z₂ : ℝ} (ha : 0 ≤ la) (hb : 0 ≤ lb) (hc : 0 ≤ lc)
    (h : 0 < la + lb + lc) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    (la / z₁ ^ 2 + lb / z₂ ^ 2 + lc) ^ (-(1 / 2 : ℝ)) =
      (la * z₁ / z₁ ^ 3 + lb * z₂ / z₂ ^ 3 + lc) /
        ((la / z₁ ^ 2 + lb / z₂ ^ 2 + lc) * Real.sqrt (la / z₁ ^ 2 + lb / z₂ ^ 2 + lc)) := by
  have e : la * z₁ / z₁ ^ 3 + lb * z₂ / z₂ ^ 3 + lc = la / z₁ ^ 2 + lb / z₂ ^ 2 + lc := by
    field_simp
  set r := la / z₁ ^ 2 + lb / z₂ ^ 2 + lc with hr
  have r0 : 0 < r := by
    have h1 : 0 ≤ la / z₁ ^ 2 := div_nonneg ha (sq_nonneg _)
    have h2 : 0 ≤ lb / z₂ ^ 2 := div_nonneg hb (sq_nonneg _)
    rcases ha.lt_or_eq with ha' | ha'
    · have := div_pos ha' (pow_pos hz₁ 2)
      linarith
    rcases hb.lt_or_eq with hb' | hb'
    · have := div_pos hb' (pow_pos hz₂ 2)
      linarith
    · linarith
  rw [e, Real.rpow_neg r0.le, ← Real.sqrt_eq_rpow, div_mul_eq_div_div, div_self r0.ne',
    inv_eq_one_div]

/-- A1: for nonnegative la, lb, lc of positive sum, the power mean
(la/u₁² + lb/u₂² + lc)^(−1/2) is concave on the open positive quadrant. -/
theorem elevated_concave (la lb lc : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb) (hc : 0 ≤ lc)
    (h : 0 < la + lb + lc) :
    ConcaveOn ℝ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2}
      (fun u => (la / u.1 ^ 2 + lb / u.2 ^ 2 + lc) ^ (-(1 / 2 : ℝ))) := by
  have quad : {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2} = Ioi 0 ×ˢ Ioi 0 := by
    ext u
    simp
  have cvx : Convex ℝ {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2} := by
    rw [quad]
    exact (convex_Ioi 0).prod (convex_Ioi 0)
  refine ⟨cvx, fun x hx y hy a b ha' hb' hab => ?_⟩
  have hz := cvx hx hy ha' hb' hab
  set z := a • x + b • y with hzdef
  have z1 : z.1 = a * x.1 + b * y.1 := by simp [hzdef]
  have z2 : z.2 = a * x.2 + b * y.2 := by simp [hzdef]
  have fx := mean_le_tangent ha hb hc h hz.1 hz.2 hx.1 hx.2
  have fy := mean_le_tangent ha hb hc h hz.1 hz.2 hy.1 hy.2
  have fz := mean_eq_tangent ha hb hc h hz.1 hz.2
  simp only [smul_eq_mul]
  rw [fz]
  set D := (la / z.1 ^ 2 + lb / z.2 ^ 2 + lc) * Real.sqrt (la / z.1 ^ 2 + lb / z.2 ^ 2 + lc)
  have lin : (la * z.1 / z.1 ^ 3 + lb * z.2 / z.2 ^ 3 + lc) / D =
      a * ((la * x.1 / z.1 ^ 3 + lb * x.2 / z.2 ^ 3 + lc) / D) +
        b * ((la * y.1 / z.1 ^ 3 + lb * y.2 / z.2 ^ 3 + lc) / D) := by
    rw [z1, z2]
    have hb2 : b = 1 - a := by linarith
    subst hb2
    ring
  rw [lin]
  exact add_le_add (mul_le_mul_of_nonneg_left fx ha') (mul_le_mul_of_nonneg_left fy hb')

end Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart

open Electrostatics Finset Challenge Lone Offplane.Line Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-! ## The pairing of `ℝ × ℝ` -/

/-- The product `Line.dot` as a continuous bilinear map. -/
def dotB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of `dotB`. -/
theorem dotB_apply (c w : ℝ × ℝ) : dotB c w = dot c w := by
  simp [dotB, dot]

/-- Lemma A in the plane of parameters. Let K be an open set of `ℝ × ℝ` and P : ℝ × ℝ → ℝ,
F, u : ℝ × ℝ → ℝ × ℝ maps with derivatives P' z, F' z, u' z at each point z of K. Suppose
u is injective on K; at each z of K the critical relation P' z w = dot (F z) (u' z w) holds
for all w, and F' z is surjective; and the support inequality
P z' − dot (F z) (u z') ≤ P z − dot (F z) (u z) holds for all z, z' of K. Then F is
injective on K. -/
theorem injOn_of_support {K : Set (ℝ × ℝ)} (opn : IsOpen K) {P : ℝ × ℝ → ℝ}
    {F u : ℝ × ℝ → ℝ × ℝ} {P' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)}
    {F' u' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    (hP : ∀ z ∈ K, HasFDerivAt P (P' z) z) (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z)
    (hu : ∀ z ∈ K, HasFDerivAt u (u' z) z) (inj : Set.InjOn u K)
    (crit : ∀ z ∈ K, ∀ w, P' z w = dot (F z) (u' z w))
    (surj : ∀ z ∈ K, Function.Surjective (F' z))
    (support : ∀ z ∈ K, ∀ z' ∈ K, P z' - dot (F z) (u z') ≤ P z - dot (F z) (u z)) :
    Set.InjOn F K := by
  refine injOn_of_support_pairing opn dotB (fun d h => ?_) hP hF hu inj
    (fun z hz w => by rw [dotB_apply]; exact crit z hz w) surj
    (fun z hz z' hz' => by rw [dotB_apply, dotB_apply]; exact support z hz z' hz')
  have h0 := h d
  rw [dotB_apply, dot] at h0
  have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  exact Prod.ext h1 h2

/-! ## Two marked negative sites: definitions -/

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- The charges q with the charge at site k replaced by −c.1 and that at site l by −c.2. -/
def charges (q : Fin n → ℝ) (k l : Fin n) (c : ℝ × ℝ) : Fin n → ℝ :=
  Function.update (Function.update q k (-c.1)) l (-c.2)

/-- The point of coordinates z: the midpoint of sites k and l, plus z.1 times half the
displacement from site k to site l, plus z.2 times e. Site k has coordinates (−1, 0) and
site l has coordinates (1, 0). -/
def place (p : Fin n → Space) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : Space :=
  (1 / 2 : ℝ) • (p k + p l) + (z.1 / 2) • (p l - p k) + z.2 • e

/-- The vector of `place` for a direction w of the coordinates. -/
def step (p : Fin n → Space) (k l : Fin n) (e : Space) (w : ℝ × ℝ) : Space :=
  (w.1 / 2) • (p l - p k) + w.2 • e

/-- The linear part of `place`. -/
def stepL (p : Fin n → Space) (k l : Fin n) (e : Space) : (ℝ × ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • (p l - p k)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e

/-- The open upper half-plane of the coordinates. -/
def upper : Set (ℝ × ℝ) :=
  {z | 0 < z.2}

/-- The chart u: the inverse distances of the point of coordinates z from sites k and l. -/
def chart (p : Fin n → Space) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 / dist (place p k l e z) (p k), 1 / dist (place p k l e z) (p l))

/-- The positive potential P: the potential of the charges with zero at sites k and l, at
the point of coordinates z. -/
def pot (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : ℝ :=
  potential (charges q k l 0) p (place p k l e z)

/-- The first coefficient of G in the basis A, B, by the rule of Cramer for the Gram
matrix. -/
def cramerA (G A B : Space) : ℝ :=
  (⟪G, A⟫ * ‖B‖ ^ 2 - ⟪G, B⟫ * ⟪A, B⟫) / (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2)

/-- The second coefficient of G in the basis A, B, by the rule of Cramer for the Gram
matrix. -/
def cramerB (G A B : Space) : ℝ :=
  (⟪G, B⟫ * ‖A‖ ^ 2 - ⟪G, A⟫ * ⟪A, B⟫) / (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2)

/-- The charge map at a point x of space. With A = x − p k, B = x − p l and G the field of
the charges with zero at sites k and l, the coefficients of G in the basis A, B by the rule
of Cramer, multiplied by the cubed distances from x to sites k and l. -/
def chargeAt (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x : Space) : ℝ × ℝ :=
  (cramerA (field p (charges q k l 0) x) (x - p k) (x - p l) * dist x (p k) ^ 3,
    cramerB (field p (charges q k l 0) x) (x - p k) (x - p l) * dist x (p l) ^ 3)

/-- The charge map F of the coordinates: `chargeAt` at the point of coordinates z. -/
def charge (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  chargeAt p q k l (place p k l e z)

/-- The region K: the coordinates z of the upper half-plane whose point is no site and at
which, for the charges `charge z` at sites k and l, the weights have negative sum and the
fold is positive. -/
def region (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ (∀ j, place p k l e z ≠ p j) ∧
    ∑ j, weight p (charges q k l (charge p q k l e z)) (place p k l e z) j < 0 ∧
      0 < Offplane.fold p (charges q k l (charge p q k l e z)) (place p k l e z)}

/-! ## Elementary facts -/

theorem stepL_apply (w : ℝ × ℝ) : stepL p k l e w = step p k l e w := by
  simp only [stepL, step, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  module

theorem place_eq (z : ℝ × ℝ) :
    place p k l e z = (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z := by
  rw [stepL_apply, place, step, add_assoc]

theorem hasFDerivAt_place (z : ℝ × ℝ) : HasFDerivAt (place p k l e) (stepL p k l e) z := by
  have h : place p k l e = fun z => (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z :=
    funext place_eq
  rw [h]
  exact (stepL p k l e).hasFDerivAt.const_add _

/-- The point of coordinates z minus site k. -/
theorem place_sub_left (z : ℝ × ℝ) :
    place p k l e z - p k = ((z.1 + 1) / 2) • (p l - p k) + z.2 • e := by
  simp only [place]
  module

/-- The point of coordinates z minus site l. -/
theorem place_sub_right (z : ℝ × ℝ) :
    place p k l e z - p l = ((z.1 - 1) / 2) • (p l - p k) + z.2 • e := by
  simp only [place]
  module

/-- The inner product of two combinations of p l − p k and e, for e orthogonal to
p l − p k. -/
theorem inner_combo (perp : ⟪e, p l - p k⟫ = 0) (α β α' β' : ℝ) :
    ⟪α • (p l - p k) + β • e, α' • (p l - p k) + β' • e⟫ =
      α * α' * ‖p l - p k‖ ^ 2 + β * β' * ‖e‖ ^ 2 := by
  have perp' : ⟪p l - p k, e⟫ = 0 := by rw [real_inner_comm]; exact perp
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, perp, perp']
  ring

/-- The squared norm of α (p l − p k) + β e, for e orthogonal to p l − p k. -/
theorem norm_combo_sq (perp : ⟪e, p l - p k⟫ = 0) (α β : ℝ) :
    ‖α • (p l - p k) + β • e‖ ^ 2 = α ^ 2 * ‖p l - p k‖ ^ 2 + β ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, perp,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

/-- With every site in the plane ⟪v, ·⟫ = b and e orthogonal to v, the point of every
coordinates is in the plane. -/
theorem place_level (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0) (z : ℝ × ℝ) :
    ⟪v, place p k l e z⟫ = b := by
  simp only [place, inner_add_right, inner_smul_right, inner_sub_right, level, hve]
  ring

/-- For e orthogonal to p l − p k, the inner product of e with the point of coordinates z
minus site k is z.2 ‖e‖². -/
theorem place_side (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) :
    ⟪e, place p k l e z - p k⟫ = z.2 * ‖e‖ ^ 2 := by
  rw [place_sub_left, inner_add_right, real_inner_smul_right, real_inner_smul_right, perp,
    real_inner_self_eq_norm_sq]
  ring

/-- For e nonzero and orthogonal to p l − p k, the point of coordinates z of the upper
half-plane is neither site k nor site l. -/
theorem place_ne_marked (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upper) : place p k l e z ≠ p k ∧ place p k l e z ≠ p l := by
  have side := place_side (k := k) (l := l) perp z
  have pos : 0 < z.2 * ‖e‖ ^ 2 := mul_pos hz (by positivity)
  constructor
  · intro h
    rw [h, sub_self, inner_zero_right] at side
    linarith
  · intro h
    have side' : ⟪e, place p k l e z - p l⟫ = z.2 * ‖e‖ ^ 2 := by
      have : place p k l e z - p l = place p k l e z - p k - (p l - p k) := by abel
      rw [this, inner_sub_right, side, perp, sub_zero]
    rw [h, sub_self, inner_zero_right] at side'
    linarith

/-- For distinct sites k and l and e nonzero and orthogonal to p l − p k, the chart is
injective on the upper half-plane: two circles about sites k and l meet in at most one
point on each side of the line through them. -/
theorem chart_injOn (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) :
    Set.InjOn (chart p k l e) upper := by
  intro z hz z' hz' h
  obtain ⟨hk, hl⟩ := place_ne_marked (k := k) (l := l) (p := p) perp e0 hz
  obtain ⟨hk', hl'⟩ := place_ne_marked (k := k) (l := l) (p := p) perp e0 hz'
  have dk : dist (place p k l e z) (p k) = dist (place p k l e z') (p k) := by
    have h1 := congrArg Prod.fst h
    simp only [chart, one_div] at h1
    exact inv_injective h1
  have dl : dist (place p k l e z) (p l) = dist (place p k l e z') (p l) := by
    have h2 := congrArg Prod.snd h
    simp only [chart, one_div] at h2
    exact inv_injective h2
  have sk := congrArg (· ^ 2) dk
  have sl := congrArg (· ^ 2) dl
  simp only [dist_eq_norm, place_sub_left, place_sub_right, norm_combo_sq perp] at sk sl
  have d0 : 0 < ‖p l - p k‖ ^ 2 := by
    have : p l - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
    positivity
  have e0' : 0 < ‖e‖ ^ 2 := by positivity
  have h1 : z.1 = z'.1 := by
    have : (z.1 - z'.1) * ‖p l - p k‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have h2 : z.2 ^ 2 = z'.2 ^ 2 := by
    rw [h1] at sk
    have : (z.2 ^ 2 - z'.2 ^ 2) * ‖e‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have h2' : z.2 = z'.2 := by
    have hz0 : (0 : ℝ) < z.2 := hz
    have hz0' : (0 : ℝ) < z'.2 := hz'
    nlinarith [sq_nonneg (z.2 - z'.2), sq_nonneg (z.2 + z'.2)]
  exact Prod.ext h1 h2'

/-- The charges at sites other than k and l, and the change at k and l. -/
private theorem charges_each (kl : k ≠ l) (c : ℝ × ℝ) (j : Fin n) :
    charges q k l c j = charges q k l 0 j - (if j = k then c.1 else 0) -
      (if j = l then c.2 else 0) := by
  by_cases jl : j = l
  · subst jl
    simp [charges, Ne.symm kl]
  · by_cases jk : j = k
    · subst jk
      simp [charges, jl]
    · simp [charges, jl, jk]

/-- The charge at site k is −c.1, for distinct marked sites. -/
theorem charges_left (kl : k ≠ l) (c : ℝ × ℝ) : charges q k l c k = -c.1 := by
  simp [charges, kl]

/-- The charge at site l is −c.2. -/
theorem charges_right (c : ℝ × ℝ) : charges q k l c l = -c.2 := by
  simp [charges]

/-- The charge at a site other than k and l is unchanged. -/
theorem charges_other {j : Fin n} (jk : j ≠ k) (jl : j ≠ l) (c : ℝ × ℝ) :
    charges q k l c j = q j := by
  simp [charges, jk, jl]

/-- For distinct marked sites, the potential of the charges with −c.1 at site k and −c.2 at
site l is the positive potential minus c.1 over the distance to site k and c.2 over the
distance to site l. -/
theorem potential_charges (kl : k ≠ l) (c : ℝ × ℝ) (x : Space) :
    potential (charges q k l c) p x =
      potential (charges q k l 0) p x - c.1 / dist x (p k) - c.2 / dist x (p l) := by
  have each (j : Fin n) : charges q k l c j = charges q k l 0 j -
      (if j = k then c.1 else 0) - (if j = l then c.2 else 0) := by
    by_cases jl : j = l
    · subst jl
      simp [charges, Ne.symm kl]
    · by_cases jk : j = k
      · subst jk
        simp [charges, jl]
      · simp [charges, jl, jk]
  simp only [potential, Kelvin.potential, each, sub_div, sum_sub_distrib, ite_div, zero_div,
    sum_ite_eq', mem_univ, if_true]

/-- The field of the charges with −c.1 at site k and −c.2 at site l is the field of the
charges with zero there, minus c.1 / r_k³ times x − p k and c.2 / r_l³ times x − p l. -/
theorem field_charges (kl : k ≠ l) (c : ℝ × ℝ) (x : Space) :
    field p (charges q k l c) x = field p (charges q k l 0) x -
      (c.1 / dist x (p k) ^ 3) • (x - p k) - (c.2 / dist x (p l) ^ 3) • (x - p l) := by
  simp only [field, weight, charges_each kl c, sub_div, sub_smul, sum_sub_distrib, ite_div,
    zero_div, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]

/-- With all sites in the plane ⟪v, ·⟫ = b, the field at a point of the plane is orthogonal
to v. -/
theorem field_perp {q' : Fin n → ℝ} (level : ∀ j, ⟪v, p j⟫ = b) (on : ⟪v, x⟫ = b) :
    ⟪v, field p q' x⟫ = 0 := by
  simp only [field, inner_sum, real_inner_smul_right, inner_sub_right, on, level, sub_self,
    mul_zero, sum_const_zero]

/-- The vector `step w` is orthogonal to v, for e orthogonal to v and the sites in the
plane. -/
theorem step_perp (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0) (w : ℝ × ℝ) :
    ⟪v, step p k l e w⟫ = 0 := by
  simp only [step, inner_add_right, inner_smul_right, inner_sub_right, level, hve]
  ring

/-- The vector `step w` is zero only for w zero, for distinct sites k, l and e nonzero and
orthogonal to p l − p k. -/
theorem step_ne_zero (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {w : ℝ × ℝ} (hw : w ≠ 0) : step p k l e w ≠ 0 := by
  intro h
  have sq := norm_combo_sq (p := p) (k := k) (l := l) perp (w.1 / 2) w.2
  rw [← step, h, norm_zero] at sq
  have d0 : 0 < ‖p l - p k‖ ^ 2 := by
    have : p l - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
    positivity
  have e0' : 0 < ‖e‖ ^ 2 := by positivity
  have a : (w.1 / 2) ^ 2 * ‖p l - p k‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg (w.1 / 2)) d0.le, mul_nonneg (sq_nonneg w.2) e0'.le]
  have c : w.2 ^ 2 * ‖e‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg (w.1 / 2)) d0.le, mul_nonneg (sq_nonneg w.2) e0'.le]
  have w1 : w.1 = 0 := by
    rcases mul_eq_zero.mp a with h | h
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    · linarith
  have w2 : w.2 = 0 := by
    rcases mul_eq_zero.mp c with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · linarith
  exact hw (Prod.ext w1 w2)

/-! ## Linear algebra in the plane -/

/-- The inner product of two combinations of orthonormal vectors. -/
private theorem inner_frame {e₁ e₂ : Space} (n₁ : ‖e₁‖ = 1) (n₂ : ‖e₂‖ = 1)
    (orth : ⟪e₁, e₂⟫ = 0) (a c a' c' : ℝ) :
    ⟪a • e₁ + c • e₂, a' • e₁ + c' • e₂⟫ = a * a' + c * c' := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, n₁, n₂, orth, real_inner_comm e₁ e₂]
  ring

/-- In the plane orthogonal to a unit vector v, a vector orthogonal to two vectors of
nonzero Gram determinant is zero. -/
theorem perp_zero (hv : ‖v‖ = 1) {R A B : Space} (vR : ⟪v, R⟫ = 0) (vA : ⟪v, A⟫ = 0)
    (vB : ⟪v, B⟫ = 0) (RA : ⟪R, A⟫ = 0) (RB : ⟪R, B⟫ = 0)
    (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) : R = 0 := by
  obtain ⟨e₁, e₂, n₁, n₂, orth, -, -, span⟩ := Offplane.frame hv
  have coord (X Y : Space) (hX : ⟪v, X⟫ = 0) (hY : ⟪v, Y⟫ = 0) :
      ⟪X, Y⟫ = ⟪X, e₁⟫ * ⟪Y, e₁⟫ + ⟪X, e₂⟫ * ⟪Y, e₂⟫ := by
    conv_lhs => rw [span X hX, span Y hY]
    exact inner_frame n₁ n₂ orth _ _ _ _
  rw [coord R A vR vA] at RA
  rw [coord R B vR vB] at RB
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, coord A A vA vA,
    coord B B vB vB, coord A B vA vB] at gram
  have det0 : ⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫ ≠ 0 := fun h => gram (by
    linear_combination (⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫) * h)
  have r1 : ⟪R, e₁⟫ = 0 := by
    have : ⟪R, e₁⟫ * (⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫) = 0 := by
      linear_combination ⟪B, e₂⟫ * RA - ⟪A, e₂⟫ * RB
    exact (mul_eq_zero.mp this).resolve_right det0
  have r2 : ⟪R, e₂⟫ = 0 := by
    have : ⟪R, e₂⟫ * (⟪A, e₁⟫ * ⟪B, e₂⟫ - ⟪A, e₂⟫ * ⟪B, e₁⟫) = 0 := by
      linear_combination ⟪A, e₁⟫ * RB - ⟪B, e₁⟫ * RA
    exact (mul_eq_zero.mp this).resolve_right det0
  rw [span R vR, r1, r2, zero_smul, zero_smul, add_zero]

/-- Two vectors of nonzero Gram determinant are linearly independent. -/
theorem indep {A B : Space} (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) {a c : ℝ}
    (h : a • A + c • B = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (fun X => ⟪X, A⟫) h
  have h2 := congrArg (fun X => ⟪X, B⟫) h
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at h1 h2
  rw [real_inner_comm A B] at h1
  constructor
  · have : a * (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2) = 0 := by
      linear_combination ‖B‖ ^ 2 * h1 - ⟪A, B⟫ * h2
    exact (mul_eq_zero.mp this).resolve_right gram
  · have : c * (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2) = 0 := by
      linear_combination ‖A‖ ^ 2 * h2 - ⟪A, B⟫ * h1
    exact (mul_eq_zero.mp this).resolve_right gram

/-- A vector G of the plane orthogonal to the unit vector v, with A and B in that plane of
nonzero Gram determinant, is `cramerA G A B` times A plus `cramerB G A B` times B. -/
theorem cramer (hv : ‖v‖ = 1) {G A B : Space} (vG : ⟪v, G⟫ = 0) (vA : ⟪v, A⟫ = 0)
    (vB : ⟪v, B⟫ = 0) (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) :
    G = cramerA G A B • A + cramerB G A B • B := by
  have keyA : cramerA G A B * ‖A‖ ^ 2 + cramerB G A B * ⟪A, B⟫ = ⟪G, A⟫ := by
    rw [cramerA, cramerB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff gram]
    ring
  have keyB : cramerA G A B * ⟪A, B⟫ + cramerB G A B * ‖B‖ ^ 2 = ⟪G, B⟫ := by
    rw [cramerA, cramerB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff gram]
    ring
  rw [← sub_eq_zero]
  refine perp_zero hv ?_ vA vB ?_ ?_ gram
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, vG,
      vA, vB]
    ring
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm A B]
    linear_combination -keyA
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linear_combination -keyB

/-- The Gram determinant of the displacements of the point of z from sites k and l is
z.2² ‖p l − p k‖² ‖e‖², for e orthogonal to p l − p k. -/
theorem gram_place (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) :
    ‖place p k l e z - p k‖ ^ 2 * ‖place p k l e z - p l‖ ^ 2 -
        ⟪place p k l e z - p k, place p k l e z - p l⟫ ^ 2 =
      z.2 ^ 2 * ‖p l - p k‖ ^ 2 * ‖e‖ ^ 2 := by
  rw [place_sub_left, place_sub_right, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_combo perp, inner_combo perp, inner_combo perp]
  ring

/-- The Gram determinant at the point of coordinates of the upper half-plane is positive,
for distinct sites k, l and e nonzero and orthogonal to p l − p k. -/
theorem gram_pos (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upper) :
    0 < ‖place p k l e z - p k‖ ^ 2 * ‖place p k l e z - p l‖ ^ 2 -
        ⟪place p k l e z - p k, place p k l e z - p l⟫ ^ 2 := by
  rw [gram_place perp]
  have : p l - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
  have h2 : (0 : ℝ) < z.2 := hz
  positivity

/-- For e nonzero and orthogonal to v and to p l − p k, every point x of the plane
⟪v, ·⟫ = b of the sites is the point of some coordinates. -/
theorem place_surj (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (on : ⟪v, x⟫ = b) :
    ∃ z, place p k l e z = x := by
  obtain ⟨e₁, e₂, n₁, n₂, orth, -, -, span⟩ := Offplane.frame hv
  set d := p l - p k with hd
  set y := x - (1 / 2 : ℝ) • (p k + p l) with hy
  have d0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm kl)
  have Dd : 0 < ‖d‖ ^ 2 := by positivity
  have De : 0 < ‖e‖ ^ 2 := by positivity
  set α := ⟪y, d⟫ / ‖d‖ ^ 2 with hα
  set β := ⟪y, e⟫ / ‖e‖ ^ 2 with hβ
  set r := y - α • d - β • e with hr
  have vd : ⟪v, d⟫ = 0 := by rw [hd, inner_sub_right, level, level, sub_self]
  have vy : ⟪v, y⟫ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right, inner_add_right, level, level, on]
    ring
  have vr : ⟪v, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, vy, vd, hve]
    ring
  have ed : ⟪e, d⟫ = 0 := perp
  have rd : ⟪r, d⟫ = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ed, hα]
    field_simp
    ring
  have re : ⟪r, e⟫ = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm e d, ed, hβ]
    field_simp
    ring
  -- coordinates in the frame
  have sr := span r vr
  have sd := span d vd
  have se := span e hve
  have nd : ‖d‖ ^ 2 = ⟪d, e₁⟫ ^ 2 + ⟪d, e₂⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [sd]
    rw [inner_frame n₁ n₂ orth]
    ring
  have ne : ‖e‖ ^ 2 = ⟪e, e₁⟫ ^ 2 + ⟪e, e₂⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [se]
    rw [inner_frame n₁ n₂ orth]
    ring
  have rd' : ⟪r, e₁⟫ * ⟪d, e₁⟫ + ⟪r, e₂⟫ * ⟪d, e₂⟫ = 0 := by
    rw [← inner_frame n₁ n₂ orth, ← sr, ← sd, rd]
  have re' : ⟪r, e₁⟫ * ⟪e, e₁⟫ + ⟪r, e₂⟫ * ⟪e, e₂⟫ = 0 := by
    rw [← inner_frame n₁ n₂ orth, ← sr, ← se, re]
  have ed' : ⟪d, e₁⟫ * ⟪e, e₁⟫ + ⟪d, e₂⟫ * ⟪e, e₂⟫ = 0 := by
    rw [← inner_frame n₁ n₂ orth, ← sd, ← se, real_inner_comm e d, ed]
  set det := ⟪d, e₁⟫ * ⟪e, e₂⟫ - ⟪d, e₂⟫ * ⟪e, e₁⟫ with hdet
  have det2 : det ^ 2 = ‖d‖ ^ 2 * ‖e‖ ^ 2 := by
    rw [nd, ne, hdet]
    linear_combination (-1 : ℝ) * (⟪d, e₁⟫ * ⟪e, e₁⟫ + ⟪d, e₂⟫ * ⟪e, e₂⟫) * ed'
  have det0 : det ≠ 0 := by
    intro h
    rw [h] at det2
    nlinarith [mul_pos Dd De]
  have r1 : ⟪r, e₁⟫ = 0 := by
    have : ⟪r, e₁⟫ * det = 0 := by
      rw [hdet]
      linear_combination ⟪e, e₂⟫ * rd' - ⟪d, e₂⟫ * re'
    exact (mul_eq_zero.mp this).resolve_right det0
  have r2 : ⟪r, e₂⟫ = 0 := by
    have : ⟪r, e₂⟫ * det = 0 := by
      rw [hdet]
      linear_combination ⟪d, e₁⟫ * re' - ⟪e, e₁⟫ * rd'
    exact (mul_eq_zero.mp this).resolve_right det0
  have r0 : r = 0 := by rw [sr, r1, r2, zero_smul, zero_smul, add_zero]
  refine ⟨(2 * α, β), ?_⟩
  have : y = α • d + β • e := by
    rw [hr] at r0
    rw [← sub_eq_zero, ← r0]
    abel
  simp only [place]
  rw [show 2 * α / 2 = α by ring, ← hd, add_assoc, ← this, hy]
  abel

/-! ## (i) equilibria and (ii) crests -/

/-- (i) For distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, and e nonzero and
orthogonal to v and to p l − p k, let z be coordinates of the upper half-plane whose point
is no site. That point is an equilibrium of the charges with −c.1 at site k and −c.2 at
site l exactly when the charge map at z is c. -/
theorem equilibrium_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (kl' : k ≠ l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upper) (away : ∀ j, place p k l e z ≠ p j) (c : ℝ × ℝ) :
    place p k l e z ∈ equilibria (charges q k l c) p ↔ charge p q k l e z = c := by
  set x := place p k l e z with hx
  have on : ⟪v, x⟫ = b := by
    simp only [hx, place, inner_add_right, inner_smul_right, inner_sub_right, level, hve]
    ring
  have vA : ⟪v, x - p k⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have vB : ⟪v, x - p l⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have gram := (gram_pos kl perp e0 hz).ne'
  have dec := cramer hv (field_perp (q' := charges q k l 0) level on) vA vB gram
  set s := cramerA (field p (charges q k l 0) x) (x - p k) (x - p l)
  set t := cramerB (field p (charges q k l 0) x) (x - p k) (x - p l)
  have rk : 0 < dist x (p k) := dist_pos.mpr (away k)
  have rl : 0 < dist x (p l) := dist_pos.mpr (away l)
  have fc : field p (charges q k l c) x =
      (s - c.1 / dist x (p k) ^ 3) • (x - p k) + (t - c.2 / dist x (p l) ^ 3) • (x - p l) := by
    rw [field_charges kl', dec]
    module
  have ch : charge p q k l e z = (s * dist x (p k) ^ 3, t * dist x (p l) ^ 3) := rfl
  rw [mem_iff, Equilibrium, ch, fc]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨h1, h2⟩ := indep gram h
    refine Prod.ext ?_ ?_
    · simp only
      rw [sub_eq_zero] at h1
      rw [h1]
      field_simp
    · simp only
      rw [sub_eq_zero] at h2
      rw [h2]
      field_simp
  · intro h
    refine ⟨away, ?_⟩
    have h1 : s = c.1 / dist x (p k) ^ 3 := by
      rw [← congrArg Prod.fst h]
      field_simp
    have h2 : t = c.2 / dist x (p l) ^ 3 := by
      rw [← congrArg Prod.snd h]
      field_simp
    rw [h1, h2, sub_self, sub_self, zero_smul, zero_smul, add_zero]

/-- (ii) Under the hypotheses of `equilibrium_iff`, let the point of z be an equilibrium of
the charges with −c.1 at site k and −c.2 at site l. The second derivative of their
potential is negative on every nonzero vector orthogonal to v exactly when z is in the
region. -/
theorem crest_iff_region (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (kl' : k ≠ l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upper) (away : ∀ j, place p k l e z ≠ p j) {c : ℝ × ℝ}
    (eq : place p k l e z ∈ equilibria (charges q k l c) p) :
    (∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) (place p k l e z) ![w, w] < 0) ↔
        z ∈ region p q k l e := by
  have hc := (equilibrium_iff hv level kl kl' hve perp e0 hz away c).mp eq
  rw [Offplane.crest_iff hv level (place_level level hve z) away]
  constructor
  · rintro ⟨m, f⟩
    exact ⟨hz, away, by rw [hc]; exact m, by rw [hc]; exact f⟩
  · rintro ⟨-, -, m, f⟩
    rw [hc] at m f
    exact ⟨m, f⟩

/-! ## Derivatives: the critical relation and (iii) J^T DF = H -/

/-- The potential of fixed charges is twice continuously differentiable at a point that is
not a site. -/
theorem potential_contDiffAt {q' : Fin n → ℝ} (away : ∀ j, x ≠ p j) :
    ContDiffAt ℝ 2 (potential q' p) x := by
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away j))
    (dist_ne_zero.mpr (away j))

/-- The inner product of two differentiable maps is differentiable. -/
@[fun_prop] private theorem inner_differentiableAt {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ (fun t => ⟪f t, g t⟫) y :=
  hf.inner ℝ hg

/-- The distance to a fixed point is differentiable away from it. -/
@[fun_prop] private theorem dist_differentiableAt {a y : Space} (h : y ≠ a) :
    DifferentiableAt ℝ (fun t => dist t a) y :=
  differentiableAt_id.dist ℝ (differentiableAt_const a) h

theorem chargeAt_differentiableAt (away : ∀ j, x ≠ p j)
    (gram : ‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2 ≠ 0) :
    DifferentiableAt ℝ (chargeAt p q k l) x := by
  have hd (j : Fin n) : dist x (p j) ≠ 0 := dist_ne_zero.mpr (away j)
  have hd3 (j : Fin n) : dist x (p j) ^ 3 ≠ 0 := pow_ne_zero 3 (hd j)
  unfold chargeAt cramerA cramerB field weight
  simp only [← real_inner_self_eq_norm_sq] at gram ⊢
  fun_prop (disch := first | assumption | exact hd _ | exact hd3 _ | exact away _)

/-- The inverse distance to a point a has, at a point y other than a, the derivative minus
the inner product with (y − a) / |y − a|³. -/
theorem inv_hasFDerivAt {a y : Space} (h : y ≠ a) :
    HasFDerivAt (fun t => 1 / dist t a) (-innerSL ℝ ((1 / dist y a ^ 3) • (y - a))) y := by
  have e : (fun t => 1 / dist t a) = Kelvin.potential ![a] ![(1 : ℝ)] := by
    funext t
    simp [Kelvin.potential]
  have away : ∀ i, y ≠ (![a] : Fin 1 → Space) i := fun i => by
    fin_cases i
    simpa using h
  have d : DifferentiableAt ℝ (Kelvin.potential ![a] ![(1 : ℝ)]) y :=
    (potential_contDiffAt (q' := ![(1 : ℝ)]) away).differentiableAt (by norm_num)
  rw [e]
  have hd := d.hasFDerivAt
  rw [fderiv_kelvin_potential away] at hd
  have hf : field ![a] ![(1 : ℝ)] y = (1 / dist y a ^ 3) • (y - a) := by
    rw [field, Fin.sum_univ_one]
    simp [weight]
  rwa [hf] at hd

/-- The positive potential has, at coordinates whose point is no site, the derivative minus
the inner product of the field of the positive charges with `step`. -/
theorem pot_hasFDerivAt {z : ℝ × ℝ} (away : ∀ j, place p k l e z ≠ p j) :
    HasFDerivAt (pot p q k l e)
      ((-innerSL ℝ (field p (charges q k l 0) (place p k l e z))).comp (stepL p k l e)) z := by
  have d := (potential_contDiffAt (q' := charges q k l 0) away).differentiableAt (by norm_num)
  have h := d.hasFDerivAt.comp z (hasFDerivAt_place z)
  rw [fderiv_kelvin_potential away] at h
  exact h

/-- The chart has, at coordinates whose point is neither site k nor site l, the derivative
whose components are minus the inner products of (x − p k) / r_k³ and (x − p l) / r_l³ with
`step`. -/
theorem chart_hasFDerivAt {z : ℝ × ℝ} (hk : place p k l e z ≠ p k)
    (hl : place p k l e z ≠ p l) :
    HasFDerivAt (chart p k l e)
      (((-innerSL ℝ ((1 / dist (place p k l e z) (p k) ^ 3) •
          (place p k l e z - p k))).comp (stepL p k l e)).prod
        ((-innerSL ℝ ((1 / dist (place p k l e z) (p l) ^ 3) •
          (place p k l e z - p l))).comp (stepL p k l e))) z :=
  ((inv_hasFDerivAt hk).comp z (hasFDerivAt_place z)).prodMk
    ((inv_hasFDerivAt hl).comp z (hasFDerivAt_place z))

/-- The point of the coordinates is a smooth function of them. -/
theorem place_contDiff : ContDiff ℝ 2 (place p k l e) := by
  rw [show place p k l e = fun z => (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z from
    funext place_eq]
  exact contDiff_const.add (stepL p k l e).contDiff

/-- The chart is twice continuously differentiable at coordinates whose point is neither
site k nor site l. -/
theorem chart_contDiffAt {z : ℝ × ℝ} (hk : place p k l e z ≠ p k)
    (hl : place p k l e z ≠ p l) : ContDiffAt ℝ 2 (chart p k l e) z :=
  (contDiffAt_const.div (place_contDiff.contDiffAt.dist ℝ contDiffAt_const hk)
    (dist_ne_zero.mpr hk)).prodMk
    (contDiffAt_const.div (place_contDiff.contDiffAt.dist ℝ contDiffAt_const hl)
      (dist_ne_zero.mpr hl))

/-- For distinct sites k, l and e nonzero and orthogonal to p l − p k, the positive
potential, the chart and the charge map are differentiable at the coordinates of the upper
half-plane whose point is no site. -/
theorem differentiableAt (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upper) (away : ∀ j, place p k l e z ≠ p j) :
    DifferentiableAt ℝ (pot p q k l e) z ∧ DifferentiableAt ℝ (chart p k l e) z ∧
      DifferentiableAt ℝ (charge p q k l e) z := by
  obtain ⟨hk, hl⟩ := place_ne_marked (p := p) (k := k) (l := l) perp e0 hz
  exact ⟨(pot_hasFDerivAt away).differentiableAt, (chart_hasFDerivAt hk hl).differentiableAt,
    (chargeAt_differentiableAt away (gram_pos kl perp e0 hz).ne').comp z
      (hasFDerivAt_place z).differentiableAt⟩

/-- The critical relation: under the hypotheses of `equilibrium_iff`, the derivative of the
positive potential along w is the product of the charge map with the derivative of the
chart along w. -/
theorem pot_fderiv (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upper) (away : ∀ j, place p k l e z ≠ p j) (w : ℝ × ℝ) :
    fderiv ℝ (pot p q k l e) z w =
      dot (charge p q k l e z) (fderiv ℝ (chart p k l e) z w) := by
  obtain ⟨hk, hl⟩ := place_ne_marked (p := p) (k := k) (l := l) perp e0 hz
  rw [(pot_hasFDerivAt away).fderiv, (chart_hasFDerivAt hk hl).fderiv]
  set x := place p k l e z with hx
  have on : ⟪v, x⟫ = b := place_level level hve z
  have vA : ⟪v, x - p k⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have vB : ⟪v, x - p l⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have gram := (gram_pos kl perp e0 hz).ne'
  have dec := cramer hv (field_perp (q' := charges q k l 0) level on) vA vB gram
  set s := cramerA (field p (charges q k l 0) x) (x - p k) (x - p l)
  set t := cramerB (field p (charges q k l 0) x) (x - p k) (x - p l)
  have ch : charge p q k l e z = (s * dist x (p k) ^ 3, t * dist x (p l) ^ 3) := rfl
  have rk : dist x (p k) ≠ 0 := dist_ne_zero.mpr hk
  have rl : dist x (p l) ≠ 0 := dist_ne_zero.mpr hl
  rw [ch]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
    ContinuousLinearMap.prod_apply, dot]
  conv_lhs => rw [dec]
  simp only [inner_add_left, real_inner_smul_left]
  field_simp
  ring

/-- (iii) The derivative identity J^T DF = H: under the hypotheses of `equilibrium_iff`,
the second derivative along the coordinates, at z, of the potential of the charges
`charge z` on the directions w and w' is the product of the derivative of the charge map
along w with the derivative of the chart along w'. -/
theorem hessian_eq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (kl' : k ≠ l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upper) (away : ∀ j, place p k l e z ≠ p j) (w w' : ℝ × ℝ) :
    iteratedFDeriv ℝ 2
        (fun y => potential (charges q k l (charge p q k l e z)) p (place p k l e y)) z
          ![w, w'] =
      dot (fderiv ℝ (charge p q k l e) z w) (fderiv ℝ (chart p k l e) z w') := by
  set c := charge p q k l e z with hc
  have near : ∀ᶠ y in 𝓝 z, y ∈ upper ∧ ∀ j, place p k l e y ≠ p j :=
    (continuous_snd.continuousAt.eventually (lt_mem_nhds hz)).and
      (eventually_all.mpr fun j => (hasFDerivAt_place z).continuousAt.eventually_ne (away j))
  let Φ : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).comp dotB
  have hΦ (m : ℝ × ℝ) (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u : ℝ × ℝ) : Φ m T u = dot m (T u) := by
    simp [Φ, dotB_apply]
  have split : (fun y => potential (charges q k l c) p (place p k l e y)) =
      fun y => pot p q k l e y - dotL c (chart p k l e y) := by
    funext y
    rw [potential_charges kl', dotL_apply]
    simp only [pot, chart, dot]
    ring
  have eq1 : fderiv ℝ (fun y => potential (charges q k l c) p (place p k l e y)) =ᶠ[𝓝 z]
      fun y => Φ (charge p q k l e y - c) (fderiv ℝ (chart p k l e) y) := by
    refine near.mono fun y ⟨hy, ay⟩ => ?_
    obtain ⟨dP, dU, -⟩ := differentiableAt (q := q) kl perp e0 hy ay
    have hd : HasFDerivAt (fun y => pot p q k l e y - dotL c (chart p k l e y))
        (fderiv ℝ (pot p q k l e) y - (dotL c).comp (fderiv ℝ (chart p k l e) y)) y :=
      dP.hasFDerivAt.sub ((dotL c).hasFDerivAt.comp y dU.hasFDerivAt)
    rw [split, hd.fderiv]
    refine ContinuousLinearMap.ext fun u => ?_
    rw [hΦ]
    change fderiv ℝ (pot p q k l e) y u - dotL c (fderiv ℝ (chart p k l e) y u) = _
    rw [pot_fderiv hv level kl hve perp e0 hy ay, dotL_apply]
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  obtain ⟨hk, hl⟩ := place_ne_marked (p := p) (k := k) (l := l) perp e0 hz
  obtain ⟨-, -, dF⟩ := differentiableAt (q := q) kl perp e0 hz away
  have d2 : DifferentiableAt ℝ (fderiv ℝ (chart p k l e)) z :=
    ((chart_contDiffAt hk hl).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hB := Φ.hasFDerivAt_of_bilinear (dF.hasFDerivAt.sub_const c) d2.hasFDerivAt
  rw [iteratedFDeriv_two_apply, eq1.fderiv_eq, hB.fderiv]
  simp [hΦ, hc, dot]

/-- The second derivative of a function of space along the coordinates is its second
derivative at the point along the vectors `step` of the directions. -/
theorem hessian_place (f : Space → ℝ) (z w w' : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f (place p k l e z)) :
    iteratedFDeriv ℝ 2 (fun y => f (place p k l e y)) z ![w, w'] =
      iteratedFDeriv ℝ 2 f (place p k l e z) ![step p k l e w, step p k l e w'] := by
  set L := stepL p k l e
  have cont : ContinuousAt (place p k l e) z := (hasFDerivAt_place z).continuousAt
  have near : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 f (place p k l e y) :=
    cont.eventually (hf.eventually (by simp))
  have h : fderiv ℝ (fun y => f (place p k l e y)) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ f (place p k l e y)).comp L := near.mono fun y hy =>
    ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hasFDerivAt_place y)).fderiv
  have d2 : DifferentiableAt ℝ (fderiv ℝ f) (place p k l e z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let C : (Space →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) Space ℝ).flip L
  have hC : HasFDerivAt (fun y => (fderiv ℝ f (place p k l e y)).comp L)
      (C.comp ((fderiv ℝ (fderiv ℝ f) (place p k l e z)).comp L)) z :=
    C.hasFDerivAt.comp z (d2.hasFDerivAt.comp z (hasFDerivAt_place z))
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h.fderiv_eq, hC.fderiv]
  simp [C, L, stepL_apply]

/-- (iii') On the region the derivative of the charge map is injective, hence surjective:
H is negative definite and H(w, w) is the product of DF w with the derivative of the chart
along w. -/
theorem fderiv_charge_injective (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (kl' : k ≠ l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ region p q k l e) : Function.Injective (fderiv ℝ (charge p q k l e) z) := by
  obtain ⟨up, away, m, f⟩ := hz
  refine (injective_iff_map_eq_zero (fderiv ℝ (charge p q k l e) z)).mpr fun w hw => ?_
  by_contra w0
  have neg := (Offplane.crest_iff hv level (place_level level hve z) away).mpr ⟨m, f⟩
    (step p k l e w) (step_perp level hve w) (step_ne_zero kl perp e0 w0)
  have h := hessian_eq (q := q) hv level kl kl' hve perp e0 up away w w
  rw [hessian_place _ z w w (potential_contDiffAt away)] at h
  have hw' : fderiv ℝ (charge p q k l e) z w = 0 := hw
  rw [hw'] at h
  simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h
  linarith

/-- The charge at a fixed site is a continuous function of the pair of marked charges. -/
theorem charges_continuous (j : Fin n) : Continuous fun c : ℝ × ℝ => charges q k l c j := by
  simp only [charges, Function.update_apply]
  split_ifs <;> fun_prop

/-- For distinct sites k, l and e nonzero and orthogonal to p l − p k, the region is
open. -/
theorem region_open (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) :
    IsOpen (region p q k l e) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, away, m, f⟩
  have cF : ContinuousAt (charge p q k l e) z :=
    (differentiableAt (q := q) kl perp e0 hz away).2.2.continuousAt
  have cP : ContinuousAt (place p k l e) z := (hasFDerivAt_place z).continuousAt
  have cq (j : Fin n) : ContinuousAt (fun y => charges q k l (charge p q k l e y) j) z :=
    (charges_continuous j).continuousAt.comp cF
  have cd (j : Fin n) : ContinuousAt (fun y => dist (place p k l e y) (p j)) z :=
    cP.dist continuousAt_const
  have hd (j : Fin n) : dist (place p k l e z) (p j) ≠ 0 := dist_ne_zero.mpr (away j)
  have cw (j : Fin n) : ContinuousAt
      (fun y => weight p (charges q k l (charge p q k l e y)) (place p k l e y) j) z :=
    (cq j).div ((cd j).pow 3) (pow_ne_zero 3 (hd j))
  have cW : ContinuousAt
      (fun y => ∑ j, weight p (charges q k l (charge p q k l e y)) (place p k l e y) j) z :=
    tendsto_finsetSum _ fun j _ => cw j
  have cfold : ContinuousAt
      (fun y => Offplane.fold p (charges q k l (charge p q k l e y)) (place p k l e y)) z := by
    have cin (i j : Fin n) : ContinuousAt
        (fun y => ⟪place p k l e y - p i, place p k l e y - p j⟫) z :=
      (cP.sub continuousAt_const).inner (cP.sub continuousAt_const)
    have term (i j : Fin n) : ContinuousAt (fun y =>
        weight p (charges q k l (charge p q k l e y)) (place p k l e y) i *
          weight p (charges q k l (charge p q k l e y)) (place p k l e y) j *
            (1 - ⟪place p k l e y - p i, place p k l e y - p j⟫ ^ 2 /
              (dist (place p k l e y) (p i) ^ 2 * dist (place p k l e y) (p j) ^ 2))) z :=
      ((cw i).mul (cw j)).mul (continuousAt_const.sub (((cin i j).pow 2).div
        (((cd i).pow 2).mul ((cd j).pow 2))
          (mul_ne_zero (pow_ne_zero 2 (hd i)) (pow_ne_zero 2 (hd j)))))
    exact (continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => term i j)).sub (continuousAt_const.mul (cW.pow 2))
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hz),
    eventually_all.mpr fun j => cP.eventually_ne (away j), cW.eventually (gt_mem_nhds m),
    cfold.eventually (lt_mem_nhds f)] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ## (iv) Lemma A for the charge map, and the one-sided count -/

/-- (iv) Lemma A for the charge map. Under the hypotheses of `equilibrium_iff`, suppose the
support inequality (GK) on the region: for z, z' in the region, the potential of the
charges `charge z` is at the point of z' at most its value at the point of z. Then the
charge map is injective on the region. -/
theorem charge_injOn (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (kl' : k ≠ l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z)) :
    Set.InjOn (charge p q k l e) (region p q k l e) := by
  have diff {z : ℝ × ℝ} (hz : z ∈ region p q k l e) :=
    differentiableAt (q := q) kl perp e0 hz.1 hz.2.1
  refine injOn_of_support (region_open kl perp e0) (fun z hz => (diff hz).1.hasFDerivAt)
    (fun z hz => (diff hz).2.2.hasFDerivAt) (fun z hz => (diff hz).2.1.hasFDerivAt)
    ((chart_injOn kl perp e0).mono fun z hz => hz.1)
    (fun z hz w => pot_fderiv hv level kl hve perp e0 hz.1 hz.2.1 w)
    (fun z hz => LinearMap.injective_iff_surjective.mp
      (fderiv_charge_injective hv level kl kl' hve perp e0 hz)) ?_
  intro z hz z' hz'
  have h := support z hz z' hz'
  rw [potential_charges (c := charge p q k l e z) kl',
    potential_charges (c := charge p q k l e z) kl'] at h
  simp only [pot, chart, dot]
  linarith [h, show (charge p q k l e z).1 * (1 / dist (place p k l e z') (p k)) =
    (charge p q k l e z).1 / dist (place p k l e z') (p k) by ring,
    show (charge p q k l e z).2 * (1 / dist (place p k l e z') (p l)) =
    (charge p q k l e z).2 / dist (place p k l e z') (p l) by ring,
    show (charge p q k l e z).1 * (1 / dist (place p k l e z) (p k)) =
    (charge p q k l e z).1 / dist (place p k l e z) (p k) by ring,
    show (charge p q k l e z).2 * (1 / dist (place p k l e z) (p l)) =
    (charge p q k l e z).2 / dist (place p k l e z) (p l) by ring]

/-- (U) gives (GK). For distinct marked sites, let Q be a function on `ℝ × ℝ` that is
concave on the image of the region under the chart (so that image is convex), equal at the
chart of each z of the region to the positive potential at z, and with the derivative
`dotL (charge z)` at the chart of each z of the region. Then the support inequality (GK) of
`charge_injOn` holds. -/
theorem support_of_concave (kl' : k ≠ l) {Q : ℝ × ℝ → ℝ}
    (hQ : ConcaveOn ℝ (chart p k l e '' region p q k l e) Q)
    (comp : ∀ z ∈ region p q k l e, Q (chart p k l e z) = pot p q k l e z)
    (grad : ∀ z ∈ region p q k l e,
      HasFDerivAt Q (dotL (charge p q k l e z)) (chart p k l e z)) :
    ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z) := by
  intro z hz z' hz'
  have h := concave_le_tangent hQ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ (grad z hz)
  rw [comp z hz, comp z' hz', dotL_apply] at h
  rw [potential_charges (c := charge p q k l e z) kl',
    potential_charges (c := charge p q k l e z) kl']
  simp only [pot, chart, dot, Prod.fst_sub, Prod.snd_sub, mul_sub, mul_one_div] at h
  linarith

/-- (iv, in space) Under the hypotheses of `charge_injOn`, with the support inequality (GK)
on the region, for every pair c at most one equilibrium of the charges with −c.1 at site k
and −c.2 at site l, with weights of nonpositive sum, in the plane ⟪v, ·⟫ = b and strictly
on the side of e of the line through sites k and l, has second derivative of the potential
negative on every nonzero vector orthogonal to v. -/
theorem crest_subsingleton (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (kl' : k ≠ l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z))
    (c : ℝ × ℝ) :
    {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧ 0 < ⟪e, x - p k⟫ ∧
      ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
        iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton := by
  have lift {x : Space} (hx : x ∈ {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧
      0 < ⟪e, x - p k⟫ ∧ ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
        iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}) :
      ∃ z ∈ region p q k l e, place p k l e z = x ∧ charge p q k l e z = c := by
    obtain ⟨⟨eq, -⟩, on, side, crest⟩ := hx
    obtain ⟨z, rfl⟩ := place_surj hv level kl hve perp e0 on
    have up : z ∈ upper := by
      rw [place_side perp] at side
      exact (pos_iff_pos_of_mul_pos side).mpr (by positivity)
    have away := (mem_iff.mp eq).1
    exact ⟨z, (crest_iff_region hv level kl kl' hve perp e0 up away eq).mp crest, rfl,
      (equilibrium_iff hv level kl kl' hve perp e0 up away c).mp eq⟩
  intro x hx y hy
  obtain ⟨z, hz, rfl, hc⟩ := lift hx
  obtain ⟨z', hz', rfl, hc'⟩ := lift hy
  rw [charge_injOn hv level kl kl' hve perp e0 support hz hz' (hc.trans hc'.symm)]

/-- (v) One-sided configurations. Let the sites lie in the plane ⟪v, ·⟫ = b, sites k and l
be distinct, e be nonzero and orthogonal to v and to p l − p k, every other site carry a
positive charge and lie strictly on the side of −e of the line through sites k and l, and
some other site exist. Suppose the support inequality (GK) on the region. Then for every
pair c of nonnegative numbers at most one equilibrium of the charges with −c.1 at site k
and −c.2 at site l has weights of nonpositive sum and second derivative of the potential
negative on every nonzero vector orthogonal to v. -/
theorem one_sided (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l) (kl' : k ≠ l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z))
    {c : ℝ × ℝ} (c1 : 0 ≤ c.1) (c2 : 0 ≤ c.2) :
    {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton := by
  have hpos : ∀ j, 0 < charges q k l c j → -⟪e, p k⟫ < ⟪-e, p j⟫ := by
    intro j hj
    by_cases jk : j = k
    · rw [jk, charges_left kl'] at hj
      linarith
    by_cases jl : j = l
    · rw [jl, charges_right] at hj
      linarith
    have h := below j jk jl
    rw [inner_sub_right] at h
    rw [inner_neg_left]
    linarith
  have hneg : ∀ j, charges q k l c j < 0 → ⟪-e, p j⟫ ≤ -⟪e, p k⟫ := by
    intro j hj
    by_cases jk : j = k
    · rw [jk, inner_neg_left]
    by_cases jl : j = l
    · rw [jl, inner_neg_left]
      rw [inner_sub_right] at perp
      linarith
    rw [charges_other jk jl] at hj
    linarith [pos j jk jl]
  have hsome : ∃ j, 0 < charges q k l c j := by
    obtain ⟨j, jk, jl⟩ := other
    exact ⟨j, by rw [charges_other jk jl]; exact pos j jk jl⟩
  intro x hx y hy
  have into {x : Space} (hx : x ∈ {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 →
      w ≠ 0 → iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}) :
      x ∈ {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧ 0 < ⟪e, x - p k⟫ ∧
        ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
          iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0} := by
    obtain ⟨-, above⟩ := Offplane.Twin.Count.apart hpos hneg hsome hx.1
    refine ⟨hx.1, ?_, ?_, hx.2⟩
    · by_contra off
      have mem : x ∈ Offplane.side p (charges q k l c) v b (⟪v, x⟫ - b) :=
        ⟨hx.1.1, mul_self_pos.mpr (sub_ne_zero.mpr off)⟩
      rw [Offplane.Twin.Count.apart_side level hpos hneg hsome] at mem
      exact mem
    · rw [inner_neg_left] at above
      rw [inner_sub_right]
      linarith
  exact crest_subsingleton hv level kl kl' hve perp e0 support c (into hx) (into hy)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Bridge.Chart
