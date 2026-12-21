import Navier.Stokes3Analytic.WeakStrongDefs
import Navier.Stokes3Analytic.EnergyIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Topology.Algebra.Order.Floor

/-! Weak-strong uniqueness in the coefficient energy class.

`unique_weak`: for `0 < ν`, a forcing `g` of finite energy and two weak solutions `u`, `w` in
`CoeffEnergySolution ν L T u0 g` (same datum, same forcing), if `u` is real and its Wiener norm
`∑ ‖u t l‖` is summable and at most `M` at every `t ∈ [0, T]`, then `w t = u t` on `[0, T]`.
Nothing beyond the class is asked of `w`: no reality, no `ℓ¹` bound, no pointwise enstrophy, no
restart inequality. `unique_weak_halfline` applies it on every `[0, T]`.

The proof is the relative energy argument in coefficients. Per mode both paths are a datum plus
the primitive of an integrable function, so `Re ⟪u t l, w t l⟫` follows by integration by parts
for absolutely continuous functions on the six real coordinates of `ℂ³` (`primitive_mul`,
`re_inner_primitive`, `CoeffEnergySolution.mode_cross`); no series is differentiated. The cross
integrand is summed over modes by `hasSum_integral_of_summable_integral_norm` under the majorant
of `sum_abs_cross_le`, integrable because both dissipations are finite
(`CoeffEnergySolution.hasSum_integral_cross`). Adding the two energy inequalities and subtracting
twice the cross identity cancels the force exactly. The nonlinear terms collapse to
`∑ triTerm (w - u) (w - u) u` (`nonlinear_eq`): `∑ triTerm u u w = -∑ triTerm u w u` by the skew
symmetry of a real solenoidal advector under `(l, m) ↦ (m, l)` (`tsum_triTerm_swap`), and
`∑ triTerm d u u = 0` for every solenoidal `d` and real `u` under `(l, m) ↦ (-m, -l)`
(`tsum_triTerm_self`). With `u` in `ℓ¹` and both fields of finite energy and enstrophy, every
double sum is absolutely summable (`summable_major_out`, `summable_major_adv`),
`|∑ triTerm d d u| ≤ A₀(u) √E(d) √D(d)`, and `2 A x y - 2 ν y² ≤ A² x² / (2 ν)` absorbs the
dissipation of `d` (`relative_le`). This gives
`E(w t - u t) ≤ M² / (2 ν) ∫_0^t E(w s - u s)` (`relative_energy_le`), and `gronwall_zero`
(Picard iteration, `f t ≤ B (κ t)ⁿ / n!`; Mathlib at this pin has no integral Gronwall lemma) ends
at `E(w t - u t) = 0`. -/

namespace Navier.Stokes3Analytic.WeakStrong

open Set Filter Topology MeasureTheory Bilinear Energy
open scoped ENNReal

/-! ### Double sums of nonnegative families -/

/-- A nonnegative double family whose rows are summable with sums at most `x l * K`, for a
summable `x`, is summable with sum at most `(∑ x) K`. -/
theorem summable_prod_of_rows {F : Mode × Mode → ℝ} {x : Mode → ℝ} {K : ℝ} (hF : 0 ≤ F)
    (rows : ∀ l, Summable fun m => F (l, m)) (bound : ∀ l, ∑' m, F (l, m) ≤ x l * K)
    (hx : Summable x) : Summable F ∧ ∑' p, F p ≤ (∑' l, x l) * K := by
  have outer : Summable fun l => ∑' m, F (l, m) :=
    (hx.mul_right K).of_nonneg_of_le (fun l => tsum_nonneg fun m => hF _) bound
  have hs : Summable F := (summable_prod_of_nonneg hF).mpr ⟨rows, outer⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, ← tsum_mul_right]
  exact Summable.tsum_le_tsum bound outer (hx.mul_right K)

/-- Cauchy-Schwarz along two reindexings of the modes. -/
theorem cs_equiv {y z : Mode → ℝ} (hy0 : ∀ m, 0 ≤ y m) (hz0 : ∀ m, 0 ≤ z m)
    (hy : Summable fun m => y m ^ 2) (hz : Summable fun m => z m ^ 2) (e f : Mode ≃ Mode) :
    (Summable fun m => y (e m) * z (f m)) ∧
      ∑' m, y (e m) * z (f m) ≤ √(∑' m, y m ^ 2) * √(∑' m, z m ^ 2) := by
  have ey : ∑' m, y (e m) ^ 2 = ∑' m, y m ^ 2 := e.tsum_eq fun k => y k ^ 2
  have ez : ∑' m, z (f m) ^ 2 = ∑' m, z m ^ 2 := f.tsum_eq fun k => z k ^ 2
  have h := tsum_mul_le_sqrt (f := fun m => y (e m)) (g := fun m => z (f m)) (fun _ => hy0 _)
    (fun _ => hz0 _) ((e.summable_iff (f := fun k => y k ^ 2)).mpr hy)
    ((f.summable_iff (f := fun k => z k ^ 2)).mpr hz)
  rw [ey, ez] at h
  exact h

/-- `∑_(l, m) x l y (l - m) z m ≤ (∑ x) √(∑ y²) √(∑ z²)`: `ℓ¹` at the output mode. -/
theorem summable_conv_out {x y z : Mode → ℝ} (hx0 : ∀ l, 0 ≤ x l) (hy0 : ∀ m, 0 ≤ y m)
    (hz0 : ∀ m, 0 ≤ z m) (hx : Summable x) (hy : Summable fun m => y m ^ 2)
    (hz : Summable fun m => z m ^ 2) :
    (Summable fun p : Mode × Mode => x p.1 * (y (p.1 - p.2) * z p.2)) ∧
      ∑' p : Mode × Mode, x p.1 * (y (p.1 - p.2) * z p.2) ≤
        (∑' l, x l) * (√(∑' m, y m ^ 2) * √(∑' m, z m ^ 2)) := by
  have row := fun l => cs_equiv hy0 hz0 hy hz (Equiv.subLeft l) (Equiv.refl Mode)
  exact summable_prod_of_rows (K := √(∑' m, y m ^ 2) * √(∑' m, z m ^ 2))
    (fun p => mul_nonneg (hx0 _) (mul_nonneg (hy0 _) (hz0 _)))
    (fun l => (row l).1.mul_left (x l))
    (fun l => by
      show ∑' m, x l * (y (l - m) * z m) ≤ _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (row l).2 (hx0 l)) hx

/-- `∑_(l, m) x l y (l - m) z m ≤ (∑ y) √(∑ x²) √(∑ z²)`: `ℓ¹` at the advector mode, by the
shear `(l, m) ↦ (l - m, m)`. -/
theorem summable_conv_adv {x y z : Mode → ℝ} (hx0 : ∀ l, 0 ≤ x l) (hy0 : ∀ m, 0 ≤ y m)
    (hz0 : ∀ m, 0 ≤ z m) (hx : Summable fun l => x l ^ 2) (hy : Summable y)
    (hz : Summable fun m => z m ^ 2) :
    (Summable fun p : Mode × Mode => x p.1 * (y (p.1 - p.2) * z p.2)) ∧
      ∑' p : Mode × Mode, x p.1 * (y (p.1 - p.2) * z p.2) ≤
        (∑' k, y k) * (√(∑' l, x l ^ 2) * √(∑' m, z m ^ 2)) := by
  set G : Mode × Mode → ℝ := fun q => y q.1 * (x (q.1 + q.2) * z q.2) with hG
  have row := fun k => cs_equiv hx0 hz0 hx hz (Equiv.addLeft k) (Equiv.refl Mode)
  obtain ⟨sG, bG⟩ := summable_prod_of_rows (F := G) (x := y)
    (K := √(∑' l, x l ^ 2) * √(∑' m, z m ^ 2))
    (fun q => mul_nonneg (hy0 _) (mul_nonneg (hx0 _) (hz0 _)))
    (fun k => (row k).1.mul_left (y k))
    (fun k => by
      show ∑' m, y k * (x (k + m) * z m) ≤ _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (row k).2 (hy0 k)) hy
  have eq : (fun p : Mode × Mode => x p.1 * (y (p.1 - p.2) * z p.2)) = G ∘ shear :=
    funext fun p => by
      simp only [hG, Function.comp_apply, shear, Equiv.coe_fn_mk, sub_add_cancel]
      ring
  rw [eq, shear.summable_iff]
  exact ⟨sG, (le_of_eq (shear.tsum_eq G)).trans bG⟩

/-! ### The trilinear form -/

/-- The absolute majorant `‖e l‖ ‖a (l - m)‖ |kappa m| ‖c m‖` of `triTerm L a c e (l, m)`
(`abs_triTerm_le`). -/
noncomputable def major (L : Lengths) (a c e : Coeff) (p : Mode × Mode) : ℝ :=
  ‖e p.1‖ * (‖a (p.1 - p.2)‖ * (‖kappa L p.2‖ * ‖c p.2‖))

/-- The majorant with `e` in `ℓ¹`: `∑ major ≤ A₀(e) √E(a) √D(c)`. -/
theorem summable_major_out {L : Lengths} {a c e : Coeff} (ha : InE a) (hc : InD L c)
    (he : Summable fun l => ‖e l‖) :
    Summable (major L a c e) ∧
      ∑' p, major L a c e p ≤ (∑' l, ‖e l‖) * (√(energy a) * √(enstrophy L c)) := by
  have hc' : Summable fun m => (‖kappa L m‖ * ‖c m‖) ^ 2 := by
    unfold InD at hc
    simpa only [mul_pow] using hc
  have ec : ∑' m, (‖kappa L m‖ * ‖c m‖) ^ 2 = enstrophy L c := by
    simp only [mul_pow]
    rfl
  have h := summable_conv_out (x := fun l => ‖e l‖) (y := fun k => ‖a k‖)
    (z := fun m => ‖kappa L m‖ * ‖c m‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => by positivity) he ha hc'
  rw [ec] at h
  exact h

/-- The majorant with `a` in `ℓ¹`: `∑ major ≤ A₀(a) √E(e) √D(c)`. -/
theorem summable_major_adv {L : Lengths} {a c e : Coeff} (he : InE e) (hc : InD L c)
    (ha : Summable fun l => ‖a l‖) :
    Summable (major L a c e) ∧
      ∑' p, major L a c e p ≤ (∑' k, ‖a k‖) * (√(energy e) * √(enstrophy L c)) := by
  have hc' : Summable fun m => (‖kappa L m‖ * ‖c m‖) ^ 2 := by
    unfold InD at hc
    simpa only [mul_pow] using hc
  have ec : ∑' m, (‖kappa L m‖ * ‖c m‖) ^ 2 = enstrophy L c := by
    simp only [mul_pow]
    rfl
  have h := summable_conv_adv (x := fun l => ‖e l‖) (y := fun k => ‖a k‖)
    (z := fun m => ‖kappa L m‖ * ‖c m‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => by positivity) he ha hc'
  rw [ec] at h
  exact h

/-- The summand `Re ⟪e l, i (kappa m · a (l - m)) c m⟫` of the double sum that `tsum_inner_B`
identifies with `∑ Re ⟪e l, B(a, c) l⟫`. -/
noncomputable def triTerm (L : Lengths) (a c e : Coeff) (p : Mode × Mode) : ℝ :=
  (inner ℂ (e p.1) (term L a c p.1 p.2)).re

theorem abs_triTerm_le (L : Lengths) (a c e : Coeff) (p : Mode × Mode) :
    |triTerm L a c e p| ≤ major L a c e p := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖e p.1‖ * ‖term L a c p.1 p.2‖ ≤
        ‖e p.1‖ * (‖kappa L p.2‖ * ‖a (p.1 - p.2)‖ * ‖c p.2‖) :=
        mul_le_mul_of_nonneg_left (norm_term_le L a c p.1 p.2) (norm_nonneg _)
    _ = major L a c e p := by
        unfold major
        ring

/-- A summable majorant makes `triTerm` summable and bounds its sum. -/
theorem summable_triTerm {L : Lengths} {a c e : Coeff} (hS : Summable (major L a c e)) :
    Summable (triTerm L a c e) ∧ |∑' p, triTerm L a c e p| ≤ ∑' p, major L a c e p := by
  have habs : Summable fun p => |triTerm L a c e p| :=
    hS.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_triTerm_le L a c e)
  have hn : Summable fun p => ‖triTerm L a c e p‖ := by
    simpa only [Real.norm_eq_abs] using habs
  refine ⟨hn.of_norm, ?_⟩
  calc |∑' p, triTerm L a c e p| ≤ ∑' p, |triTerm L a c e p| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ _ := habs.tsum_le_tsum (abs_triTerm_le L a c e) hS

/-- Against a solenoidal `e` the Leray projector of `B(a, c)` drops; at the mean mode both sides
vanish for solenoidal `a`. -/
theorem re_inner_B_eq {L : Lengths} {a c e : Coeff} (sa : Solenoidal L a) (se : Solenoidal L e)
    (l : Mode) : (inner ℂ (e l) (B L a c l)).re = (inner ℂ (e l) (convolve L a c l)).re := by
  by_cases zero : l = 0
  · subst zero
    have mean : convolve L a c 0 = 0 := by
      refine (tsum_congr fun m => ?_).trans tsum_zero
      rw [term, dot_output_frequency sa 0 m]
      simp [dot, kappa_zero]
    simp [B, leray, mean]
  · have orth : inner ℂ (e l) (kappaC L l) = 0 := by
      rw [← inner_conj_symm, ← dot_eq_inner]
      simp [dot, se l]
    simp [B, leray, zero, inner_sub_right, inner_smul_right, orth]

/-- `∑_l Re ⟪e l, B(a, c) l⟫` is the double sum of `triTerm`, with summable terms, for solenoidal
`a` and `e` and `a`, `c` of finite energy, once the double family is summable. -/
theorem tsum_inner_B {L : Lengths} {a c e : Coeff} (sa : Solenoidal L a) (se : Solenoidal L e)
    (ha : InE a) (hc : InE c) (hs : Summable (triTerm L a c e)) :
    (Summable fun l => (inner ℂ (e l) (B L a c l)).re) ∧
      ∑' l, (inner ℂ (e l) (B L a c l)).re = ∑' p, triTerm L a c e p := by
  have pointwise : ∀ l, (inner ℂ (e l) (B L a c l)).re = ∑' m, triTerm L a c e (l, m) :=
    fun l => by
      have row := (norm_B_le sa ha hc l).1.of_norm
      have hr := row.mapL (innerSL ℂ (e l))
      rw [re_inner_B_eq sa se l, convolve, ← innerSL_apply_apply, (innerSL ℂ (e l)).map_tsum row,
        Complex.re_tsum hr]
      rfl
  simp only [pointwise]
  exact ⟨hs.prod, hs.tsum_prod.symm⟩

/-- The convection cancellation `∑ triTerm a u u = 0` for solenoidal `a`, possibly complex, and a
real `u`: the family is odd under `(l, m) ↦ (-m, -l)`. -/
theorem tsum_triTerm_self {L : Lengths} {a u : Coeff} (sa : Solenoidal L a) (ru : IsReal u) :
    ∑' p, triTerm L a u u p = 0 := by
  have odd := EnergyIdentity.flipPair.tsum_eq (triTerm L a u u)
  have flip : ∀ p, triTerm L a u u (EnergyIdentity.flipPair p) = -triTerm L a u u p :=
    EnergyIdentity.cancelTerm_flip sa ru
  simp_rw [flip, tsum_neg] at odd
  linarith

/-- The skew identity under `(l, m) ↦ (m, l)` for a real solenoidal advector `a`. -/
theorem triTerm_swap {L : Lengths} {a : Coeff} (sa : Solenoidal L a) (ra : IsReal a)
    (c e : Coeff) (p : Mode × Mode) : triTerm L a e c p.swap = -triTerm L a c e p := by
  obtain ⟨l, m⟩ := p
  have hd : dot L l (a (m - l)) = starRingEnd ℂ (dot L m (a (l - m))) := by
    rw [dot_output_frequency sa l m]
    have conj : ∀ i, a (m - l) i = starRingEnd ℂ (a (l - m) i) := fun i => by
      rw [show m - l = -(l - m) by abel]
      exact ra (l - m) i
    simp only [dot, conj, map_sum, map_mul, Complex.conj_ofReal]
  have hc : inner ℂ (c m) (e l) = starRingEnd ℂ (inner ℂ (e l) (c m)) :=
    (inner_conj_symm (c m) (e l)).symm
  simp only [triTerm, Prod.swap, term, inner_smul_right, hd, hc]
  set α := dot L m (a (l - m))
  set z := inner ℂ (e l) (c m)
  have key : Complex.I * (starRingEnd ℂ α * starRingEnd ℂ z) =
      -starRingEnd ℂ (Complex.I * (α * z)) := by
    simp only [map_mul, Complex.conj_I]
    ring
  rw [key, Complex.neg_re, Complex.conj_re]

/-- Skew symmetry in the last two arguments for a real solenoidal advector. -/
theorem tsum_triTerm_swap {L : Lengths} {a : Coeff} (sa : Solenoidal L a) (ra : IsReal a)
    (c e : Coeff) : ∑' p, triTerm L a e c p = -∑' p, triTerm L a c e p := by
  rw [← (Equiv.prodComm Mode Mode).tsum_eq]
  simp only [Equiv.prodComm_apply, triTerm_swap sa ra, tsum_neg]

theorem summable_triTerm_swap {L : Lengths} {a : Coeff} (sa : Solenoidal L a) (ra : IsReal a)
    {c e : Coeff} (hs : Summable (triTerm L a c e)) : Summable (triTerm L a e c) := by
  have form : triTerm L a e c = (fun p => -triTerm L a c e p) ∘ Equiv.prodComm Mode Mode :=
    funext fun q => by
      simp only [Function.comp_apply, Equiv.prodComm_apply]
      rw [← triTerm_swap sa ra c e q.swap, Prod.swap_swap]
  rw [form, (Equiv.prodComm Mode Mode).summable_iff]
  exact hs.neg

theorem term_sub_left (L : Lengths) (a a' c : Coeff) (l m : Mode) :
    term L (a - a') c l m = term L a c l m - term L a' c l m := by
  simp only [term, Pi.sub_apply, Mild.dot_sub, sub_smul, smul_sub]

theorem term_add_mid (L : Lengths) (a c c' : Coeff) (l m : Mode) :
    term L a (c + c') l m = term L a c l m + term L a c' l m := by
  simp only [term, Pi.add_apply, smul_add]

/-! ### Finite energy and enstrophy of differences -/

theorem inE_sub {u v : Coeff} (hu : InE u) (hv : InE v) : InE (u - v) := by
  have hn : InE (-v) := by simpa [InE] using hv
  simpa [sub_eq_add_neg] using hu.add hn

theorem inD_sub {L : Lengths} {u v : Coeff} (hu : InD L u) (hv : InD L v) : InD L (u - v) :=
  ((hu.add hv).mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun l => by
    have t := norm_sub_le (u l) (v l)
    have n0 := norm_nonneg (u l - v l)
    have h2 : ‖u l - v l‖ ^ 2 ≤ 2 * (‖u l‖ ^ 2 + ‖v l‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u l‖ - ‖v l‖), norm_nonneg (u l), norm_nonneg (v l)]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg ‖kappa L l‖]

theorem summable_re_inner {u w : Coeff} (hu : InE u) (hw : InE w) :
    Summable fun l => (inner ℂ (u l) (w l)).re :=
  Summable.of_norm_bounded (by
    simpa using summable_norm_mul hu hw (Equiv.refl _) (Equiv.refl _)) fun l => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem summable_kappa_inner {L : Lengths} {u w : Coeff} (du : InD L u) (dw : InD L w) :
    Summable fun l => ‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re :=
  Summable.of_norm_bounded ((du.add dw).div_const 2) fun l => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |(inner ℂ (u l) (w l)).re| ≤ ‖u l‖ * ‖w l‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 := two_mul_le_sq ‖u l‖ ‖w l‖
    have k0 := sq_nonneg ‖kappa L l‖
    nlinarith

/-- `E(w - u) = E(w) + E(u) - 2 ∑ Re ⟪u l, w l⟫`. -/
theorem energy_sub {u w : Coeff} (hu : InE u) (hw : InE w) :
    energy (w - u) = energy w + energy u - 2 * ∑' l, (inner ℂ (u l) (w l)).re := by
  have h := (hw.hasSum.add hu.hasSum).sub ((summable_re_inner hu hw).hasSum.mul_left 2)
  have form : (fun l => ‖(w - u) l‖ ^ 2) =
      fun l => ‖w l‖ ^ 2 + ‖u l‖ ^ 2 - 2 * (inner ℂ (u l) (w l)).re := funext fun l => by
    simp only [Pi.sub_apply]
    rw [@norm_sub_sq ℂ, inner_re_symm, RCLike.re_to_complex]
    ring
  unfold energy
  rw [form]
  exact h.tsum_eq

/-- `D(w - u) = D(w) + D(u) - 2 ∑ |kappa l|² Re ⟪u l, w l⟫`. -/
theorem enstrophy_sub {L : Lengths} {u w : Coeff} (du : InD L u) (dw : InD L w) :
    enstrophy L (w - u) = enstrophy L w + enstrophy L u -
      2 * ∑' l, ‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re := by
  have h := (dw.hasSum.add du.hasSum).sub ((summable_kappa_inner du dw).hasSum.mul_left 2)
  have form : (fun l => ‖kappa L l‖ ^ 2 * ‖(w - u) l‖ ^ 2) = fun l =>
      ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2 + ‖kappa L l‖ ^ 2 * ‖u l‖ ^ 2 -
        2 * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re) := funext fun l => by
    simp only [Pi.sub_apply]
    rw [@norm_sub_sq ℂ, inner_re_symm, RCLike.re_to_complex]
    ring
  unfold enstrophy
  rw [form]
  exact h.tsum_eq

/-! ### The nonlinear pairing of the relative energy -/

/-- The nonlinear terms of the relative energy collapse to one trilinear sum:
`∑ Re ⟪w, B(u, u)⟫ + ∑ Re ⟪u, B(w, w)⟫ = ∑ triTerm (w - u) (w - u) u`, for real `u` in `ℓ¹`,
both solenoidal with finite energy and enstrophy. No reality of `w` is used. -/
theorem nonlinear_eq {L : Lengths} {u w : Coeff} (hu : InE u) (hw : InE w) (du : InD L u)
    (dw : InD L w) (su : Solenoidal L u) (sw : Solenoidal L w) (ru : IsReal u)
    (lu : Summable fun l => ‖u l‖) :
    (Summable fun l => (inner ℂ (w l) (B L u u l)).re) ∧
      (Summable fun l => (inner ℂ (u l) (B L w w l)).re) ∧
      ∑' l, (inner ℂ (w l) (B L u u l)).re + ∑' l, (inner ℂ (u l) (B L w w l)).re =
        ∑' p, triTerm L (w - u) (w - u) u p := by
  set d := w - u with hd_def
  have hd : InE d := inE_sub hw hu
  have dd : InD L d := inD_sub dw du
  have sd : Solenoidal L d := solenoidal_sub sw su
  have s_uwu := (summable_triTerm (summable_major_out hu dw lu).1).1
  have s_uuw := summable_triTerm_swap su ru s_uwu
  have s_wwu := (summable_triTerm (summable_major_out hw dw lu).1).1
  have s_ddu := (summable_triTerm (summable_major_out hd dd lu).1).1
  have s_duu := (summable_triTerm (summable_major_out hd du lu).1).1
  obtain ⟨n1, e1⟩ := tsum_inner_B su sw hu hu s_uuw
  obtain ⟨n2, e2⟩ := tsum_inner_B sw su hw hw s_wwu
  refine ⟨n1, n2, ?_⟩
  rw [e1, e2, tsum_triTerm_swap su ru w u]
  have pointwise : ∀ p, triTerm L w w u p - triTerm L u w u p =
      triTerm L d d u p + triTerm L d u u p := fun p => by
    have hw' : w = d + u := by rw [hd_def, sub_add_cancel]
    simp only [triTerm]
    rw [← Complex.sub_re, ← inner_sub_right, ← term_sub_left, ← Complex.add_re,
      ← inner_add_right, ← term_add_mid, ← hw']
  have total : ∑' p, triTerm L w w u p - ∑' p, triTerm L u w u p =
      ∑' p, triTerm L d d u p + ∑' p, triTerm L d u u p := by
    rw [← s_wwu.tsum_sub s_uwu, ← s_ddu.tsum_add s_duu]
    exact tsum_congr pointwise
  rw [tsum_triTerm_self sd ru] at total
  linarith

/-! ### The cross integrand -/

/-- The cross integrand at one time: `Re ⟪F_u l, w l⟫ + Re ⟪u l, F_w l⟫`, with the mode right
sides `F_z l = -ν |kappa l|² z l - B(z, z) l + g l`. -/
noncomputable def cross (nu : ℝ) (L : Lengths) (g u w : Coeff) (l : Mode) : ℝ :=
  (inner ℂ (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u l - B L u u l + g l) (w l)).re +
    (inner ℂ (u l) (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w l - B L w w l + g l)).re

theorem cross_eq (nu : ℝ) (L : Lengths) (g u w : Coeff) (l : Mode) :
    cross nu L g u w l = -(2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)) -
      (inner ℂ (w l) (B L u u l)).re - (inner ℂ (u l) (B L w w l)).re +
      (inner ℂ (g l) (w l)).re + (inner ℂ (g l) (u l)).re := by
  have s1 : (inner ℂ (B L u u l) (w l)).re = (inner ℂ (w l) (B L u u l)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have s2 : (inner ℂ (u l) (g l)).re = (inner ℂ (g l) (u l)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  simp only [cross, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.add_re, Complex.sub_re, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rw [s1, s2]
  ring

/-- The sum of the cross integrand at one time. -/
theorem tsum_cross {nu : ℝ} {L : Lengths} {g u w : Coeff} (hg : InE g) (hu : InE u) (hw : InE w)
    (du : InD L u) (dw : InD L w) (su : Solenoidal L u) (sw : Solenoidal L w) (ru : IsReal u)
    (lu : Summable fun l => ‖u l‖) :
    Summable (cross nu L g u w) ∧ ∑' l, cross nu L g u w l =
      -(2 * nu * ∑' l, ‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re) -
        ∑' l, (inner ℂ (w l) (B L u u l)).re - ∑' l, (inner ℂ (u l) (B L w w l)).re +
        energyPair g w + energyPair g u := by
  obtain ⟨n1, n2, -⟩ := nonlinear_eq hu hw du dw su sw ru lu
  have h := ((((summable_kappa_inner du dw).hasSum.mul_left (2 * nu)).neg.sub n1.hasSum).sub
    n2.hasSum).add (summable_re_inner hg hw).hasSum |>.add (summable_re_inner hg hu).hasSum
  have form : cross nu L g u w = fun l =>
      -(2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)) -
        (inner ℂ (w l) (B L u u l)).re - (inner ℂ (u l) (B L w w l)).re +
        (inner ℂ (g l) (w l)).re + (inner ℂ (g l) (u l)).re :=
    funext (cross_eq nu L g u w)
  rw [form]
  exact ⟨h.summable, h.tsum_eq⟩

theorem sqrt_le_half (x : ℝ) (hx : 0 ≤ x) : √x ≤ (1 + x) / 2 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x - 1)]

/-- The relative energy integrand at one time:
`2 ⟨g, w⟩ + 2 ⟨g, u⟩ - 2 ∑ cross - 2 ν D(w) - 2 ν D(u) ≤ A₀(u)² / (2 ν) E(w - u)`, for `0 < ν`, `g`
of finite energy, real `u` in `ℓ¹`, and `u`, `w` solenoidal of finite energy and enstrophy. The
nonlinear terms are `triTerm d d u` by `nonlinear_eq`, bounded by `A₀(u) √E(d) √D(d)`, and
`2 A x y - 2 ν y² ≤ A² x² / (2 ν)` absorbs the dissipation of `d = w - u`. -/
theorem relative_le {nu : ℝ} {L : Lengths} {g u w : Coeff} (viscous : 0 < nu) (hg : InE g)
    (hu : InE u) (hw : InE w) (du : InD L u) (dw : InD L w) (su : Solenoidal L u)
    (sw : Solenoidal L w) (ru : IsReal u) (lu : Summable fun l => ‖u l‖) :
    2 * energyPair g w + 2 * energyPair g u - 2 * ∑' l, cross nu L g u w l -
        2 * nu * enstrophy L w - 2 * nu * enstrophy L u ≤
      (∑' l, ‖u l‖) ^ 2 / (2 * nu) * energy (w - u) := by
  obtain ⟨-, -, hN⟩ := nonlinear_eq hu hw du dw su sw ru lu
  rw [(tsum_cross (nu := nu) hg hu hw du dw su sw ru lu).2]
  have hD := enstrophy_sub du dw
  have hd : InE (w - u) := inE_sub hw hu
  have dd : InD L (w - u) := inD_sub dw du
  have bound := (summable_triTerm (summable_major_out hd dd lu).1).2.trans
    (summable_major_out hd dd lu).2
  set A := ∑' l, ‖u l‖
  set N := ∑' p, triTerm L (w - u) (w - u) u p
  set x := √(energy (w - u))
  set y := √(enstrophy L (w - u))
  have A0 : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have xx : x ^ 2 = energy (w - u) := Real.sq_sqrt (energy_nonneg _)
  have yy : y ^ 2 = enstrophy L (w - u) := Real.sq_sqrt (tsum_nonneg fun _ => by positivity)
  have hNle : N ≤ A * (x * y) := (le_abs_self N).trans bound
  have absorb : 2 * nu * (2 * (A * (x * y)) - 2 * nu * y ^ 2) ≤ A ^ 2 * x ^ 2 := by
    nlinarith [sq_nonneg (A * x - 2 * nu * y)]
  have absorb' : 2 * (A * (x * y)) - 2 * nu * y ^ 2 ≤ A ^ 2 / (2 * nu) * x ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have key : 2 * energyPair g w + 2 * energyPair g u -
      2 * (-(2 * nu * ∑' l, ‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re) -
        ∑' l, (inner ℂ (w l) (B L u u l)).re - ∑' l, (inner ℂ (u l) (B L w w l)).re +
        energyPair g w + energyPair g u) - 2 * nu * enstrophy L w - 2 * nu * enstrophy L u =
      2 * N - 2 * nu * y ^ 2 := by
    rw [yy, hD, ← hN]
    ring
  rw [key, ← xx]
  linarith

/-- The majorant `∑ ‖e l‖ ‖B(a, c) l‖ ≤ ∑ major a c e`, for `a` of finite energy and `c` of
finite enstrophy. -/
theorem norm_mul_B_le {L : Lengths} {a c e : Coeff} (ha : InE a) (hc : InD L c)
    (hS : Summable (major L a c e)) :
    (Summable fun l => ‖e l‖ * ‖B L a c l‖) ∧
      ∑' l, ‖e l‖ * ‖B L a c l‖ ≤ ∑' p, major L a c e p := by
  have hc' : Summable fun m => (‖kappa L m‖ * ‖c m‖) ^ 2 := by
    unfold InD at hc
    simpa only [mul_pow] using hc
  have row : ∀ l, Summable fun m => ‖a (l - m)‖ * (‖kappa L m‖ * ‖c m‖) := fun l =>
    (cs_equiv (y := fun k => ‖a k‖) (z := fun m => ‖kappa L m‖ * ‖c m‖)
      (fun _ => norm_nonneg _) (fun _ => by positivity) ha hc' (Equiv.subLeft l)
      (Equiv.refl _)).1
  have point : ∀ l, ‖e l‖ * ‖B L a c l‖ ≤ ∑' m, major L a c e (l, m) := fun l => by
    show _ ≤ ∑' m, ‖e l‖ * (‖a (l - m)‖ * (‖kappa L m‖ * ‖c m‖))
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have each : ∀ m, ‖term L a c l m‖ ≤ ‖a (l - m)‖ * (‖kappa L m‖ * ‖c m‖) := fun m =>
      (norm_term_le L a c l m).trans_eq (by ring)
    have tr : Summable fun m => ‖term L a c l m‖ :=
      (row l).of_nonneg_of_le (fun _ => norm_nonneg _) each
    calc ‖B L a c l‖ ≤ ∑' m, ‖term L a c l m‖ :=
          (norm_leray_le L l _).trans (norm_tsum_le_tsum_norm tr)
      _ ≤ _ := tr.tsum_le_tsum each (row l)
  have outer := hS.prod
  have s : Summable fun l => ‖e l‖ * ‖B L a c l‖ :=
    outer.of_nonneg_of_le (fun _ => by positivity) point
  refine ⟨s, ?_⟩
  rw [hS.tsum_prod]
  exact s.tsum_le_tsum point outer

/-- The cross integrand is absolutely summable at a time where `g`, `u`, `w` have finite energy,
`u`, `w` finite enstrophy and `u` is in `ℓ¹`, with
`∑ |cross| ≤ (|ν| + M √Cw) (D(u) + D(w)) + M √Cw + √E(g) (√Cw + √Cu)` under `A₀(u) ≤ M`,
`E(u) ≤ Cu` and `E(w) ≤ Cw`. No reality or solenoidality is used. -/
theorem sum_abs_cross_le {nu M Cu Cw : ℝ} {L : Lengths} {g u w : Coeff} (hg : InE g)
    (hu : InE u) (hw : InE w) (du : InD L u) (dw : InD L w) (lu : Summable fun l => ‖u l‖)
    (hA : ∑' l, ‖u l‖ ≤ M) (hEu : energy u ≤ Cu) (hEw : energy w ≤ Cw) :
    (Summable fun l => |cross nu L g u w l|) ∧ ∑' l, |cross nu L g u w l| ≤
      (|nu| + M * √Cw) * (enstrophy L u + enstrophy L w) + M * √Cw +
        √(energy g) * (√Cw + √Cu) := by
  obtain ⟨S1, B1⟩ := norm_mul_B_le hu du (summable_major_adv hw du lu).1
  have B1' := B1.trans (summable_major_adv hw du lu).2
  obtain ⟨S2, B2⟩ := norm_mul_B_le hw dw (summable_major_out hw dw lu).1
  have B2' := B2.trans (summable_major_out hw dw lu).2
  obtain ⟨S3, B3⟩ := tsum_mul_le_sqrt (f := fun l => ‖g l‖) (g := fun l => ‖w l‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hg hw
  obtain ⟨S4, B4⟩ := tsum_mul_le_sqrt (f := fun l => ‖g l‖) (g := fun l => ‖u l‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hg hu
  have S0 := (du.add dw).mul_left |nu|
  have h := (((S0.hasSum.add S1.hasSum).add S2.hasSum).add S3.hasSum).add S4.hasSum
  have point : ∀ l, |cross nu L g u w l| ≤
      |nu| * (‖kappa L l‖ ^ 2 * ‖u l‖ ^ 2 + ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2) +
        ‖w l‖ * ‖B L u u l‖ + ‖u l‖ * ‖B L w w l‖ + ‖g l‖ * ‖w l‖ + ‖g l‖ * ‖u l‖ := fun l => by
    rw [cross_eq]
    have i0 : |(inner ℂ (u l) (w l)).re| ≤ ‖u l‖ * ‖w l‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have i1 : |(inner ℂ (w l) (B L u u l)).re| ≤ ‖w l‖ * ‖B L u u l‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have i2 : |(inner ℂ (u l) (B L w w l)).re| ≤ ‖u l‖ * ‖B L w w l‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have i3 : |(inner ℂ (g l) (w l)).re| ≤ ‖g l‖ * ‖w l‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have i4 : |(inner ℂ (g l) (u l)).re| ≤ ‖g l‖ * ‖u l‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have amgm := two_mul_le_sq ‖u l‖ ‖w l‖
    have k0 := sq_nonneg ‖kappa L l‖
    have visc : |2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)| ≤
        |nu| * (‖kappa L l‖ ^ 2 * ‖u l‖ ^ 2 + ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg k0]
      have h1 := mul_le_mul_of_nonneg_left i0 k0
      have h2 : 2 * (‖kappa L l‖ ^ 2 * |(inner ℂ (u l) (w l)).re|) ≤
          ‖kappa L l‖ ^ 2 * ‖u l‖ ^ 2 + ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg nu)
      linarith
    have t := abs_add_le (-(2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)) -
      (inner ℂ (w l) (B L u u l)).re - (inner ℂ (u l) (B L w w l)).re +
      (inner ℂ (g l) (w l)).re) (inner ℂ (g l) (u l)).re
    have t2 := abs_add_le (-(2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)) -
      (inner ℂ (w l) (B L u u l)).re - (inner ℂ (u l) (B L w w l)).re)
      (inner ℂ (g l) (w l)).re
    have t3 := abs_sub (-(2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)) -
      (inner ℂ (w l) (B L u u l)).re) (inner ℂ (u l) (B L w w l)).re
    have t4 := abs_sub (-(2 * nu * (‖kappa L l‖ ^ 2 * (inner ℂ (u l) (w l)).re)))
      (inner ℂ (w l) (B L u u l)).re
    rw [abs_neg] at t4
    linarith
  have summ : Summable fun l => |cross nu L g u w l| :=
    h.summable.of_nonneg_of_le (fun _ => abs_nonneg _) point
  refine ⟨summ, (summ.tsum_le_tsum point h.summable).trans ?_⟩
  rw [h.tsum_eq, tsum_mul_left, Summable.tsum_add du dw]
  set A := ∑' l, ‖u l‖
  have A0 : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have Du0 : 0 ≤ enstrophy L u := tsum_nonneg fun _ => by positivity
  have Dw0 : 0 ≤ enstrophy L w := tsum_nonneg fun _ => by positivity
  have ew : √(energy w) ≤ √Cw := Real.sqrt_le_sqrt hEw
  have eu : √(energy u) ≤ √Cu := Real.sqrt_le_sqrt hEu
  have M0 : 0 ≤ M := A0.trans hA
  have AE : A * √(energy w) ≤ M * √Cw := mul_le_mul hA ew (Real.sqrt_nonneg _) M0
  have su := sqrt_le_half _ Du0
  have sw := sqrt_le_half _ Dw0
  have MC0 : 0 ≤ M * √Cw := mul_nonneg M0 (Real.sqrt_nonneg _)
  have p1 : A * (√(energy w) * √(enstrophy L u)) ≤ M * √Cw * ((1 + enstrophy L u) / 2) := by
    rw [← mul_assoc]
    exact mul_le_mul AE su (Real.sqrt_nonneg _) MC0
  have p2 : A * (√(energy w) * √(enstrophy L w)) ≤ M * √Cw * ((1 + enstrophy L w) / 2) := by
    rw [← mul_assoc]
    exact mul_le_mul AE sw (Real.sqrt_nonneg _) MC0
  have g0 := Real.sqrt_nonneg (energy g)
  have p3 : √(energy g) * √(energy w) ≤ √(energy g) * √Cw := mul_le_mul_of_nonneg_left ew g0
  have p4 : √(energy g) * √(energy u) ≤ √(energy g) * √Cu := mul_le_mul_of_nonneg_left eu g0
  have p5 : 0 ≤ M * √Cw * (enstrophy L u + enstrophy L w) := mul_nonneg MC0 (by linarith)
  change |nu| * (enstrophy L u + enstrophy L w) + ∑' l, ‖w l‖ * ‖B L u u l‖ +
    ∑' l, ‖u l‖ * ‖B L w w l‖ + ∑' l, ‖g l‖ * ‖w l‖ + ∑' l, ‖g l‖ * ‖u l‖ ≤ _
  have B3' : ∑' l, ‖g l‖ * ‖w l‖ ≤ √(energy g) * √(energy w) := B3
  have B4' : ∑' l, ‖g l‖ * ‖u l‖ ≤ √(energy g) * √(energy u) := B4
  nlinarith

/-! ### Time integration of one mode -/

/-- Integration by parts for two primitives: with `F x = a + ∫_0^x φ` and `G x = b + ∫_0^x ψ`,
`F t G t - a b = ∫_0^t (φ G + F ψ)`. Both are absolutely continuous, and their derivatives are
`φ` and `ψ` almost everywhere by Lebesgue differentiation. -/
theorem primitive_mul {φ ψ : ℝ → ℝ} {a b t : ℝ} (hφ : IntervalIntegrable φ volume 0 t)
    (hψ : IntervalIntegrable ψ volume 0 t) :
    (a + ∫ s in (0 : ℝ)..t, φ s) * (b + ∫ s in (0 : ℝ)..t, ψ s) - a * b =
      ∫ s in (0 : ℝ)..t,
        (φ s * (b + ∫ r in (0 : ℝ)..s, ψ r) + (a + ∫ r in (0 : ℝ)..s, φ r) * ψ s) := by
  set F : ℝ → ℝ := fun x => a + ∫ r in (0 : ℝ)..x, φ r with hF
  set G : ℝ → ℝ := fun x => b + ∫ r in (0 : ℝ)..x, ψ r with hG
  have mem : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have acF : AbsolutelyContinuousOnInterval F 0 t :=
    ((LipschitzWith.const a).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hφ.absolutelyContinuousOnInterval_intervalIntegral mem)
  have acG : AbsolutelyContinuousOnInterval G 0 t :=
    ((LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hψ.absolutelyContinuousOnInterval_intervalIntegral mem)
  have parts := acF.integral_deriv_mul_eq_sub acG
  have F0 : F 0 = a := by simp [hF]
  have G0 : G 0 = b := by simp [hG]
  rw [F0, G0] at parts
  show F t * G t - a * b = _
  rw [← parts]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hφ.ae_hasDerivAt_integral, hψ.ae_hasDerivAt_integral] with x hx hy hmem
  have hmem' : x ∈ uIcc 0 t := uIoc_subset_uIcc hmem
  rw [((hx hmem' 0 mem).const_add a).deriv, ((hy hmem' 0 mem).const_add b).deriv]

/-- Real and imaginary parts of the components of `ℂ³`, as real functionals. -/
noncomputable def coord (j : Fin 3 × Bool) : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℝ :=
  (if j.2 then Complex.reCLM else Complex.imCLM).comp
    ((EuclideanSpace.proj j.1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ)

theorem coord_apply (j : Fin 3 × Bool) (x : EuclideanSpace ℂ (Fin 3)) :
    coord j x = if j.2 then (x j.1).re else (x j.1).im := by
  rcases j with ⟨i, _ | _⟩ <;> simp [coord]

theorem re_inner_eq_sum (x y : EuclideanSpace ℂ (Fin 3)) :
    (inner ℂ x y).re = ∑ j : Fin 3 × Bool, coord j x * coord j y := by
  rw [Fintype.sum_prod_type]
  simp only [coord_apply, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The real part of the product of two primitives in `ℂ³`, coordinate by coordinate. -/
theorem re_inner_primitive {φ ψ : ℝ → EuclideanSpace ℂ (Fin 3)} {x0 y0 : EuclideanSpace ℂ (Fin 3)}
    {t : ℝ} (hφ : IntervalIntegrable φ volume 0 t) (hψ : IntervalIntegrable ψ volume 0 t) :
    (inner ℂ (x0 + ∫ s in (0 : ℝ)..t, φ s) (y0 + ∫ s in (0 : ℝ)..t, ψ s)).re -
        (inner ℂ x0 y0).re =
      ∫ s in (0 : ℝ)..t, ((inner ℂ (φ s) (y0 + ∫ r in (0 : ℝ)..s, ψ r)).re +
        (inner ℂ (x0 + ∫ r in (0 : ℝ)..s, φ r) (ψ s)).re) := by
  have cφ : ∀ j, IntervalIntegrable (fun s => coord j (φ s)) volume 0 t := fun j =>
    ⟨(coord j).integrable_comp hφ.1, (coord j).integrable_comp hφ.2⟩
  have cψ : ∀ j, IntervalIntegrable (fun s => coord j (ψ s)) volume 0 t := fun j =>
    ⟨(coord j).integrable_comp hψ.1, (coord j).integrable_comp hψ.2⟩
  have sub : ∀ s ∈ uIcc 0 t, uIcc 0 s ⊆ uIcc 0 t := fun s hs =>
    uIcc_subset_uIcc left_mem_uIcc hs
  have prim : ∀ {χ : ℝ → EuclideanSpace ℂ (Fin 3)} (z0 : EuclideanSpace ℂ (Fin 3)),
      IntervalIntegrable χ volume 0 t → ∀ j, ∀ s ∈ uIcc 0 t,
        coord j (z0 + ∫ r in (0 : ℝ)..s, χ r) = coord j z0 + ∫ r in (0 : ℝ)..s, coord j (χ r) :=
    fun z0 hχ j s hs => by
      rw [map_add, (coord j).intervalIntegral_comp_comm (hχ.mono_set (sub s hs))]
  have cont : ∀ {χ : ℝ → EuclideanSpace ℂ (Fin 3)} (z0 : EuclideanSpace ℂ (Fin 3)),
      IntervalIntegrable χ volume 0 t → ∀ j,
        ContinuousOn (fun s => coord j z0 + ∫ r in (0 : ℝ)..s, coord j (χ r)) (uIcc 0 t) :=
    fun z0 hχ j => continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval'
      ⟨(coord j).integrable_comp hχ.1, (coord j).integrable_comp hχ.2⟩ left_mem_uIcc)
  have ends : ∀ j, coord j (x0 + ∫ s in (0 : ℝ)..t, φ s) * coord j (y0 + ∫ s in (0 : ℝ)..t, ψ s) -
      coord j x0 * coord j y0 = ∫ s in (0 : ℝ)..t,
        (coord j (φ s) * (coord j y0 + ∫ r in (0 : ℝ)..s, coord j (ψ r)) +
          (coord j x0 + ∫ r in (0 : ℝ)..s, coord j (φ r)) * coord j (ψ s)) := fun j => by
    rw [prim x0 hφ j t right_mem_uIcc, prim y0 hψ j t right_mem_uIcc]
    exact primitive_mul (cφ j) (cψ j)
  rw [re_inner_eq_sum, re_inner_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl
    fun j _ => ends j, ← intervalIntegral.integral_finsetSum fun j _ =>
      ((cφ j).mul_continuousOn (cont y0 hψ j)).add ((cψ j).continuousOn_mul (cont x0 hφ j))]
  refine intervalIntegral.integral_congr fun s hs => ?_
  simp only [re_inner_eq_sum, prim x0 hφ _ s hs, prim y0 hψ _ s hs, ← Finset.sum_add_distrib]

namespace CoeffEnergySolution

variable {nu T M : ℝ} {L : Lengths} {u0 g : Coeff} {u w : ℝ → Coeff}

/-- The cross identity of one mode: `Re ⟪u t l, w t l⟫ = ‖u0 l‖² + ∫_0^t cross l`. -/
theorem mode_cross (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) (l : Mode) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (inner ℂ (u t l) (w t l)).re =
      ‖u0 l‖ ^ 2 + ∫ s in (0 : ℝ)..t, cross nu L g (u s) (w s) l := by
  have key := re_inner_primitive (x0 := u0 l) (y0 := u0 l) (hu.intervalIntegrable_rhs l ht)
    (hw.intervalIntegrable_rhs l ht)
  rw [← hu.equation l t ht, ← hw.equation l t ht] at key
  have self : (inner ℂ (u0 l) (u0 l)).re = ‖u0 l‖ ^ 2 := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (u0 l))
  have congr : ∫ s in (0 : ℝ)..t,
      ((inner ℂ (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u s l - B L (u s) (u s) l + g l)
        (u0 l + ∫ r in (0 : ℝ)..s,
          (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w r l - B L (w r) (w r) l + g l))).re +
      (inner ℂ (u0 l + ∫ r in (0 : ℝ)..s,
          (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u r l - B L (u r) (u r) l + g l))
        (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • w s l - B L (w s) (w s) l + g l)).re) =
      ∫ s in (0 : ℝ)..t, cross nu L g (u s) (w s) l :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [cross]
      rw [← hu.equation l s hs', ← hw.equation l s hs']
  rw [self, congr] at key
  linarith

/-- Almost every time of `(0, T]` has finite enstrophy. -/
theorem ae_inD (h : CoeffEnergySolution nu L T u0 g w) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), InD L (w s) := by
  have meas := aemeasurable_modeDiss (L := L) measurableSet_Ioc
    (fun l => (h.continuous l).mono Ioc_subset_Icc_self)
  filter_upwards [ae_lt_top' meas h.dissipation] with s hs
  exact inD_of_modeDiss hs.ne

/-- The dissipation density, as a real function, is integrable on `(0, T]`. -/
theorem integrableOn_modeDiss (h : CoeffEnergySolution nu L T u0 g w) :
    IntegrableOn (fun s => (modeDiss L (w s)).toReal) (Ioc 0 T) :=
  integrable_toReal_of_lintegral_ne_top (aemeasurable_modeDiss measurableSet_Ioc
    (fun l => (h.continuous l).mono Ioc_subset_Icc_self)) h.dissipation

/-- The dissipation up to `t` is the real integral of the dissipation density. -/
theorem diss_toReal (h : CoeffEnergySolution nu L T u0 g w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (diss L w t).toReal = ∫ s in Ioc 0 t, (modeDiss L (w s)).toReal := by
  have meas := aemeasurable_modeDiss (L := L) (w := w) (measurableSet_Ioc (a := 0) (b := t))
    (fun l => (h.continuous l).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
  have fin : diss L w t ≠ ∞ :=
    ne_top_of_le_ne_top h.dissipation (lintegral_mono_set (Ioc_subset_Ioc_right ht.2))
  rw [integral_toReal meas (ae_lt_top' meas fin), diss]

/-- The force work `s ↦ ⟨f, w s⟩` is integrable on `(0, T]` for every `f` of finite energy. -/
theorem integrableOn_pair (h : CoeffEnergySolution nu L T u0 g w) {f : Coeff} (hf : InE f) :
    IntegrableOn (fun s => energyPair f (w s)) (Ioc 0 T) := by
  obtain ⟨C, hC⟩ := h.bounded
  have meas : AEStronglyMeasurable (fun s => energyPair f (w s)) (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_tsum (fun l => (Complex.continuous_re.comp_continuousOn
      (continuousOn_const.inner ((h.continuous l).mono Ioc_subset_Icc_self))).aestronglyMeasurable
        measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        summable_re_inner hf (h.finite s (Ioc_subset_Icc_self hs)))
  refine IntegrableOn.of_bound measure_Ioc_lt_top meas (√(energy f) * √C)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
  rw [Real.norm_eq_abs]
  exact (EnergyIdentity.abs_energyPair_le hf (h.finite s (Ioc_subset_Icc_self hs))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC s (Ioc_subset_Icc_self hs)))
      (Real.sqrt_nonneg _))

/-- The relative energy `s ↦ E(w s - u s)` is integrable on `(0, T]` and bounded by
`2 (Cw + Cu)`. -/
theorem integrableOn_energy_sub (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) {Cu Cw : ℝ}
    (hCu : ∀ t ∈ Icc 0 T, energy (u t) ≤ Cu) (hCw : ∀ t ∈ Icc 0 T, energy (w t) ≤ Cw) :
    IntegrableOn (fun s => energy (w s - u s)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, energy (w t - u t) ≤ 2 * (Cw + Cu) := by
  have bound : ∀ t ∈ Icc 0 T, energy (w t - u t) ≤ 2 * (Cw + Cu) := fun t ht => by
    have e := energy_sub (hu.finite t ht) (hw.finite t ht)
    have c := EnergyIdentity.abs_energyPair_le (hu.finite t ht) (hw.finite t ht)
    have amgm := two_mul_le_sq √(energy (u t)) √(energy (w t))
    rw [Real.sq_sqrt (energy_nonneg _), Real.sq_sqrt (energy_nonneg _)] at amgm
    have p : |∑' l, (inner ℂ (u t l) (w t l)).re| ≤ √(energy (u t)) * √(energy (w t)) := c
    have := neg_abs_le (∑' l, (inner ℂ (u t l) (w t l)).re)
    have := hCu t ht
    have := hCw t ht
    rw [e]
    linarith
  have meas : AEStronglyMeasurable (fun s => energy (w s - u s)) (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_tsum (fun l => ((((hw.continuous l).sub (hu.continuous l)).norm.pow
      2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        inE_sub (hw.finite s (Ioc_subset_Icc_self hs)) (hu.finite s (Ioc_subset_Icc_self hs)))
  refine ⟨IntegrableOn.of_bound measure_Ioc_lt_top meas (2 * (Cw + Cu))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_), bound⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
  exact bound s (Ioc_subset_Icc_self hs)

/-- One mode of the cross integrand is integrable on `(0, T]`. -/
theorem integrableOn_cross (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) (l : Mode) :
    IntegrableOn (fun s => cross nu L g (u s) (w s) l) (Ioc 0 T) := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  obtain ⟨Cw, hCw⟩ := hw.bounded
  have Fu := (hu.integrableOn_rhs l).mono_set (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := T))
  have Fw := (hw.integrableOn_rhs l).mono_set (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := T))
  have cu := ((hu.continuous l).mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume)
    measurableSet_Ioc
  have cw := ((hw.continuous l).mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume)
    measurableSet_Ioc
  have meas : AEStronglyMeasurable (fun s => cross nu L g (u s) (w s) l)
      (volume.restrict (Ioc 0 T)) :=
    (Complex.continuous_re.comp_aestronglyMeasurable (Fu.aestronglyMeasurable.inner cw)).add
      (Complex.continuous_re.comp_aestronglyMeasurable (cu.inner Fw.aestronglyMeasurable))
  refine Integrable.mono' ((Fu.norm.mul_const √Cw).add (Fw.norm.const_mul √Cu)) meas
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
  have hs' := Ioc_subset_Icc_self hs
  have wb : ‖w s l‖ ≤ √Cw :=
    (norm_le_sqrt_energy (hw.finite s hs') l).trans (Real.sqrt_le_sqrt (hCw s hs'))
  have ub : ‖u s l‖ ≤ √Cu :=
    (norm_le_sqrt_energy (hu.finite s hs') l).trans (Real.sqrt_le_sqrt (hCu s hs'))
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left wb (norm_nonneg _)))
  · exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ub (norm_nonneg _)))

/-- The mode sums of the cross integrand commute with the time integral: the sum of the
interval integrals of the modes is the interval integral of the mode sum, which is integrable on
`(0, T]`. The majorant of `sum_abs_cross_le` is integrable by the finite dissipation of both
paths. -/
theorem hasSum_integral_cross (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) (hg : InE g)
    (wiener : ∀ t ∈ Icc 0 T, Summable (fun l => ‖u t l‖) ∧ ∑' l, ‖u t l‖ ≤ M) :
    IntegrableOn (fun s => ∑' l, cross nu L g (u s) (w s) l) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasSum (fun l => ∫ s in (0 : ℝ)..t, cross nu L g (u s) (w s) l)
        (∫ s in (0 : ℝ)..t, ∑' l, cross nu L g (u s) (w s) l) := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  obtain ⟨Cw, hCw⟩ := hw.bounded
  set K : ℝ → ℝ := fun s => (|nu| + M * √Cw) * ((modeDiss L (u s)).toReal +
    (modeDiss L (w s)).toReal) + (M * √Cw + √(energy g) * (√Cw + √Cu)) with hK
  have iK : IntegrableOn K (Ioc 0 T) :=
    ((hu.integrableOn_modeDiss.add hw.integrableOn_modeDiss).const_mul _).add
      (integrableOn_const measure_Ioc_lt_top.ne)
  have good : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), (Summable fun l =>
      |cross nu L g (u s) (w s) l|) ∧ ∑' l, |cross nu L g (u s) (w s) l| ≤ K s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hu.ae_inD, hw.ae_inD] with s hs du dw
    have hs' := Ioc_subset_Icc_self hs
    obtain ⟨summ, le⟩ := sum_abs_cross_le (nu := nu) hg (hu.finite s hs') (hw.finite s hs') du
      dw (wiener s hs').1 (wiener s hs').2 (hCu s hs') (hCw s hs')
    refine ⟨summ, le.trans_eq ?_⟩
    rw [hK]
    dsimp only
    rw [toReal_modeDiss du, toReal_modeDiss dw]
    ring
  have meas : AEStronglyMeasurable (fun s => ∑' l, cross nu L g (u s) (w s) l)
      (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_tsum (fun l => (hu.integrableOn_cross hw l).aestronglyMeasurable)
      (good.mono fun s hs => by
        have : Summable fun l => ‖cross nu L g (u s) (w s) l‖ := by
          simpa only [Real.norm_eq_abs] using hs.1
        exact this.of_norm)
  have iΦ : IntegrableOn (fun s => ∑' l, cross nu L g (u s) (w s) l) (Ioc 0 T) :=
    Integrable.mono' iK meas (good.mono fun s hs => by
      have : Summable fun l => ‖cross nu L g (u s) (w s) l‖ := by
        simpa only [Real.norm_eq_abs] using hs.1
      refine (norm_tsum_le_tsum_norm this).trans ?_
      simpa only [Real.norm_eq_abs] using hs.2)
  refine ⟨iΦ, fun t ht => ?_⟩
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have each : ∀ l, Integrable (fun s => cross nu L g (u s) (w s) l)
      (volume.restrict (Ioc 0 t)) := fun l => (hu.integrableOn_cross hw l).mono_set sub
  have norms : Summable fun l => ∫ s in Ioc 0 t, ‖cross nu L g (u s) (w s) l‖ := by
    refine summable_of_sum_le (c := ∫ s in Ioc 0 t, K s)
      (fun l => integral_nonneg fun _ => norm_nonneg _) fun F => ?_
    rw [← integral_finsetSum F fun l _ => (each l).norm]
    refine integral_mono_ae (integrable_finsetSum F fun l _ => (each l).norm)
      (iK.mono_set sub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub good] with s hs
    have hn : Summable fun l => ‖cross nu L g (u s) (w s) l‖ := by
      simpa only [Real.norm_eq_abs] using hs.1
    refine (hn.sum_le_tsum F (fun _ _ => norm_nonneg _)).trans ?_
    simpa only [Real.norm_eq_abs] using hs.2
  have h := hasSum_integral_of_summable_integral_norm each norms
  simp only [intervalIntegral.integral_of_le ht.1]
  exact h

/-- The cross identity: `∑ Re ⟪u t l, w t l⟫ = E(u0) + ∫_0^t ∑ cross`. -/
theorem cross_identity (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) (hg : InE g)
    (wiener : ∀ t ∈ Icc 0 T, Summable (fun l => ‖u t l‖) ∧ ∑' l, ‖u t l‖ ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∑' l, (inner ℂ (u t l) (w t l)).re =
      energy u0 + ∫ s in (0 : ℝ)..t, ∑' l, cross nu L g (u s) (w s) l := by
  have h0 : InE u0 := hu.initial (ht.1.trans ht.2) ▸ hu.finite 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have h := h0.hasSum.add ((hu.hasSum_integral_cross hw hg wiener).2 t ht)
  unfold energy
  rw [← h.tsum_eq]
  exact tsum_congr fun l => hu.mode_cross hw l ht

end CoeffEnergySolution

/-! ### Relative energy and uniqueness -/

open CoeffEnergySolution in
/-- The relative energy inequality from zero: for `u`, `w` in the coefficient energy class with the
same datum and forcing, `g` of finite energy, `u` real with `∑ ‖u t l‖` summable and at most `M`
on `[0, T]`, and `0 < ν`, `E(w t - u t) ≤ M² / (2 ν) ∫_0^t E(w s - u s)` for every `t ∈ [0, T]`. -/
theorem relative_energy_le {nu M T : ℝ} {L : Lengths} {u0 g : Coeff} {u w : ℝ → Coeff}
    (viscous : 0 < nu) (hg : InE g) (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) (real : ∀ t ∈ Icc 0 T, IsReal (u t))
    (wiener : ∀ t ∈ Icc 0 T, Summable (fun l => ‖u t l‖) ∧ ∑' l, ‖u t l‖ ≤ M) :
    ∀ t ∈ Icc 0 T,
      energy (w t - u t) ≤ M ^ 2 / (2 * nu) * ∫ s in (0 : ℝ)..t, energy (w s - u s) := by
  intro t ht
  obtain ⟨Cu, hCu⟩ := hu.bounded
  obtain ⟨Cw, hCw⟩ := hw.bounded
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  obtain ⟨iΦ, -⟩ := hu.hasSum_integral_cross hw hg wiener
  have iPw := (hw.integrableOn_pair hg).mono_set sub
  have iPu := (hu.integrableOn_pair hg).mono_set sub
  have iDw := hw.integrableOn_modeDiss.mono_set sub
  have iDu := hu.integrableOn_modeDiss.mono_set sub
  have iEd := ((hu.integrableOn_energy_sub hw hCu hCw).1).mono_set sub
  have iΦ' := iΦ.mono_set sub
  have Ew := hw.energy_le t ht
  have Eu := hu.energy_le t ht
  have Cr := hu.cross_identity hw hg wiener ht
  have Ed := energy_sub (hu.finite t ht) (hw.finite t ht)
  rw [hw.diss_toReal ht] at Ew
  rw [hu.diss_toReal ht] at Eu
  simp only [intervalIntegral.integral_of_le ht.1] at Ew Eu Cr ⊢
  have pointwise : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      2 * energyPair g (w s) + 2 * energyPair g (u s) - 2 * ∑' l, cross nu L g (u s) (w s) l -
          2 * nu * (modeDiss L (w s)).toReal - 2 * nu * (modeDiss L (u s)).toReal ≤
        M ^ 2 / (2 * nu) * energy (w s - u s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset sub hu.ae_inD,
      ae_restrict_of_ae_restrict_of_subset sub hw.ae_inD] with s hs du dw
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [toReal_modeDiss du, toReal_modeDiss dw]
    refine (relative_le viscous hg (hu.finite s hs') (hw.finite s hs') du dw
      (hu.solenoidal s hs') (hw.solenoidal s hs') (real s hs') (wiener s hs').1).trans ?_
    have A0 : 0 ≤ ∑' l, ‖u s l‖ := tsum_nonneg fun _ => norm_nonneg _
    have AM : (∑' l, ‖u s l‖) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ A0 (wiener s hs').2 2
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right AM (by positivity))
      (energy_nonneg _)
  have j1 : IntegrableOn (fun s => 2 * energyPair g (w s) + 2 * energyPair g (u s)) (Ioc 0 t) :=
    (iPw.const_mul 2).add (iPu.const_mul 2)
  have j2 : IntegrableOn (fun s => 2 * energyPair g (w s) + 2 * energyPair g (u s) -
      2 * ∑' l, cross nu L g (u s) (w s) l) (Ioc 0 t) := j1.sub (iΦ'.const_mul 2)
  have j3 : IntegrableOn (fun s => 2 * energyPair g (w s) + 2 * energyPair g (u s) -
      2 * ∑' l, cross nu L g (u s) (w s) l - 2 * nu * (modeDiss L (w s)).toReal) (Ioc 0 t) :=
    j2.sub (iDw.const_mul _)
  have j4 : IntegrableOn (fun s => 2 * energyPair g (w s) + 2 * energyPair g (u s) -
      2 * ∑' l, cross nu L g (u s) (w s) l - 2 * nu * (modeDiss L (w s)).toReal -
        2 * nu * (modeDiss L (u s)).toReal) (Ioc 0 t) := j3.sub (iDu.const_mul _)
  have mono := setIntegral_mono_ae_restrict j4 (iEd.const_mul _) pointwise
  rw [integral_sub j3 (iDu.const_mul _), integral_sub j2 (iDw.const_mul _),
    integral_sub j1 (iΦ'.const_mul _), integral_add (iPw.const_mul 2) (iPu.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at mono
  linarith

/-- For `κ ≥ 0`, a function on `[0, T]` that is nonnegative, bounded by `B`, integrable on
`(0, T]` and satisfies `f t ≤ κ ∫_0^t f` vanishes there: by induction `f t ≤ B (κ t)ⁿ / n!`,
which tends to zero. -/
theorem gronwall_zero {T κ B : ℝ} {f : ℝ → ℝ} (hκ : 0 ≤ κ) (bound : ∀ t ∈ Icc 0 T, f t ≤ B)
    (nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t) (integrable : IntegrableOn f (Ioc 0 T))
    (ineq : ∀ t ∈ Icc 0 T, f t ≤ κ * ∫ s in (0 : ℝ)..t, f s) : ∀ t ∈ Icc 0 T, f t = 0 := by
  have iter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, f t ≤ B * ((κ * t) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using bound t ht
    | succ n ih =>
      intro t ht
      have hi : IntervalIntegrable f volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          (integrable.mono_set (Ioc_subset_Ioc_right ht.2))
      have form : (fun s => B * ((κ * s) ^ n / n.factorial)) =
          fun s => B * κ ^ n / n.factorial * s ^ n := funext fun s => by
        rw [mul_pow]
        ring
      have gi : IntervalIntegrable (fun s => B * ((κ * s) ^ n / n.factorial)) volume 0 t := by
        apply Continuous.intervalIntegrable
        fun_prop
      have mono : ∫ s in (0 : ℝ)..t, f s ≤ ∫ s in (0 : ℝ)..t, B * ((κ * s) ^ n / n.factorial) :=
        intervalIntegral.integral_mono_on ht.1 hi gi fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩
      have eval : ∫ s in (0 : ℝ)..t, B * ((κ * s) ^ n / n.factorial) =
          B * κ ^ n / n.factorial * (t ^ (n + 1) / (n + 1)) := by
        rw [form, intervalIntegral.integral_const_mul, integral_pow]
        simp
      have step := (ineq t ht).trans (mul_le_mul_of_nonneg_left mono hκ)
      rw [eval] at step
      refine step.trans_eq ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  intro t ht
  have lim : Tendsto (fun n : ℕ => B * ((κ * t) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (κ * t)).const_mul B
  exact le_antisymm (ge_of_tendsto' lim fun n => iter n t ht) (nonneg t ht)

open CoeffEnergySolution in
/-- Weak-strong uniqueness in the coefficient energy class from zero. Let `0 < ν`, `g` of finite
energy, and `u`, `w` weak solutions on `[0, T]` in `CoeffEnergySolution` with the same datum `u0`
and forcing `g`. If `u` is real and `∑ ‖u t l‖` is summable and at most `M` at every
`t ∈ [0, T]`, then `w t = u t` for every `t ∈ [0, T]`. No reality, `ℓ¹` bound, pointwise enstrophy
or restart inequality is asked of `w`. -/
theorem unique_weak {nu M T : ℝ} {L : Lengths} {u0 g : Coeff} {u w : ℝ → Coeff}
    (viscous : 0 < nu) (hg : InE g) (hu : CoeffEnergySolution nu L T u0 g u)
    (hw : CoeffEnergySolution nu L T u0 g w) (real : ∀ t ∈ Icc 0 T, IsReal (u t))
    (wiener : ∀ t ∈ Icc 0 T, Summable (fun l => ‖u t l‖) ∧ ∑' l, ‖u t l‖ ≤ M) :
    ∀ t ∈ Icc 0 T, w t = u t := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  obtain ⟨Cw, hCw⟩ := hw.bounded
  obtain ⟨integrable, bound⟩ := hu.integrableOn_energy_sub hw hCu hCw
  have zero := gronwall_zero (f := fun t => energy (w t - u t)) (by positivity) bound
    (fun t _ => energy_nonneg _) integrable (relative_energy_le viscous hg hu hw real wiener)
  intro t ht
  have z := zero t ht
  have hs : InE (w t - u t) := inE_sub (hw.finite t ht) (hu.finite t ht)
  simp only [energy] at z
  rw [← hs.hasSum_iff, hasSum_zero_iff_of_nonneg (fun _ => sq_nonneg _)] at z
  funext l
  have := congrFun z l
  simp only [Pi.zero_apply, Pi.sub_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
  exact this

/-- Weak-strong uniqueness on the half line: for `0 < ν` and `g` of finite energy, if `u` and `w`
are weak solutions in the class on every `[0, T]` with the same datum and forcing, and `u` is real
with `∑ ‖u t l‖` summable and at most `M` for every `t ≥ 0`, then `w t = u t` for every `t ≥ 0`,
by `unique_weak` on `[0, t]`. -/
theorem unique_weak_halfline {nu M : ℝ} {L : Lengths} {u0 g : Coeff} {u w : ℝ → Coeff}
    (viscous : 0 < nu) (hg : InE g) (hu : ∀ T, 0 ≤ T → CoeffEnergySolution nu L T u0 g u)
    (hw : ∀ T, 0 ≤ T → CoeffEnergySolution nu L T u0 g w) (real : ∀ t, 0 ≤ t → IsReal (u t))
    (wiener : ∀ t, 0 ≤ t → Summable (fun l => ‖u t l‖) ∧ ∑' l, ‖u t l‖ ≤ M) :
    ∀ t, 0 ≤ t → w t = u t := fun t ht =>
  unique_weak viscous hg (hu t ht) (hw t ht) (fun s hs => real s hs.1)
    (fun s hs => wiener s hs.1) t ⟨ht, le_rfl⟩

end Navier.Stokes3Analytic.WeakStrong

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_prod_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_prod_of_rows

/-- info: 'Navier.Stokes3Analytic.WeakStrong.cs_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.cs_equiv

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_conv_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_conv_out

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_conv_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_conv_adv

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_major_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_major_out

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_major_adv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_major_adv

/-- info: 'Navier.Stokes3Analytic.WeakStrong.abs_triTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.abs_triTerm_le

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_triTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_triTerm

/-- info: 'Navier.Stokes3Analytic.WeakStrong.re_inner_B_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.re_inner_B_eq

/-- info: 'Navier.Stokes3Analytic.WeakStrong.tsum_inner_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.tsum_inner_B

/-- info: 'Navier.Stokes3Analytic.WeakStrong.tsum_triTerm_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.tsum_triTerm_self

/-- info: 'Navier.Stokes3Analytic.WeakStrong.triTerm_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.triTerm_swap

/-- info: 'Navier.Stokes3Analytic.WeakStrong.tsum_triTerm_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.tsum_triTerm_swap

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_triTerm_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_triTerm_swap

/-- info: 'Navier.Stokes3Analytic.WeakStrong.term_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.term_sub_left

/-- info: 'Navier.Stokes3Analytic.WeakStrong.term_add_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.term_add_mid

/-- info: 'Navier.Stokes3Analytic.WeakStrong.inE_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.inE_sub

/-- info: 'Navier.Stokes3Analytic.WeakStrong.inD_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.inD_sub

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_re_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_re_inner

/-- info: 'Navier.Stokes3Analytic.WeakStrong.summable_kappa_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.summable_kappa_inner

/-- info: 'Navier.Stokes3Analytic.WeakStrong.energy_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.energy_sub

/-- info: 'Navier.Stokes3Analytic.WeakStrong.enstrophy_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.enstrophy_sub

/-- info: 'Navier.Stokes3Analytic.WeakStrong.nonlinear_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.nonlinear_eq

/-- info: 'Navier.Stokes3Analytic.WeakStrong.cross_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.cross_eq

/-- info: 'Navier.Stokes3Analytic.WeakStrong.tsum_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.tsum_cross

/-- info: 'Navier.Stokes3Analytic.WeakStrong.sqrt_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.sqrt_le_half

/-- info: 'Navier.Stokes3Analytic.WeakStrong.relative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.relative_le

/-- info: 'Navier.Stokes3Analytic.WeakStrong.norm_mul_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.norm_mul_B_le

/-- info: 'Navier.Stokes3Analytic.WeakStrong.sum_abs_cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.sum_abs_cross_le

/-- info: 'Navier.Stokes3Analytic.WeakStrong.primitive_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.primitive_mul

/-- info: 'Navier.Stokes3Analytic.WeakStrong.coord_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.coord_apply

/-- info: 'Navier.Stokes3Analytic.WeakStrong.re_inner_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.re_inner_eq_sum

/-- info: 'Navier.Stokes3Analytic.WeakStrong.re_inner_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.re_inner_primitive

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.mode_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.mode_cross

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.ae_inD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.ae_inD

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_modeDiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_modeDiss

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.diss_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.diss_toReal

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_pair

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_energy_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_energy_sub

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.integrableOn_cross

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.hasSum_integral_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.hasSum_integral_cross

/-- info: 'Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.cross_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.CoeffEnergySolution.cross_identity

/-- info: 'Navier.Stokes3Analytic.WeakStrong.relative_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.relative_energy_le

/-- info: 'Navier.Stokes3Analytic.WeakStrong.gronwall_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.gronwall_zero

/-- info: 'Navier.Stokes3Analytic.WeakStrong.unique_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.unique_weak

/-- info: 'Navier.Stokes3Analytic.WeakStrong.unique_weak_halfline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.WeakStrong.unique_weak_halfline
