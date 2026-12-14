import Max.Remeshing.CoalescingOwnershipGeometry
import Max.Remeshing.IndependentSlabGeometry

/-! Signed work of two unit-depth shear parents with height-independent density.
The physical base includes both x endpoints. A formal branch can extend
outside a parent because its declared density is defined at every height. -/

namespace Max.UncertainShearWork

open Set MeasureTheory
open Max.IndependentSlabGeometry (Point fiberCell integral_fiberCell)
open Max.CoalescingOwnership (shearReference shearChart shearInverse shear_chart_inverse shear_inverse_chart)

set_option autoImplicit false

noncomputable section

/-- Both parents are images of the same reference cell under their own maps. -/
def overlap (c f : ℝ → ℝ) : Set Point :=
  (shearChart c '' shearReference) ∩ (shearChart f '' shearReference)

private theorem mem_shear_parent (c : ℝ → ℝ) (p : Point) :
    p ∈ shearChart c '' shearReference ↔
      p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.2 ∈ Ioc (c p.1) (1 + c p.1) := by
  have inverse : p ∈ shearChart c '' shearReference ↔ shearInverse c p ∈ shearReference := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
    · intro h
      exact ⟨shearInverse c p, h, shear_chart_inverse c p⟩
  rw [inverse]
  change (_ ∧ _ ∧ p.2.2 - c p.1 ∈ Ioc 0 1) ↔ _
  simp only [shearInverse, mem_Ioc, and_congr_right_iff]
  intro _ _
  constructor <;> rintro ⟨l, u⟩ <;> constructor <;> linarith

theorem mem_overlap (c f : ℝ → ℝ) (p : Point) :
    p ∈ overlap c f ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      p.2.2 ∈ Ioc (max (c p.1) (f p.1)) (1 + min (c p.1) (f p.1)) := by
  simp only [overlap, mem_inter_iff, mem_shear_parent, mem_Ioc,
    max_lt_iff, ← min_add_add_left, le_min_iff]
  tauto

private theorem overlap_ae_fiberCell (c f : ℝ → ℝ) :
    overlap c f =ᵐ[volume] fiberCell (-1) 1 (fun x => max (c x) (f x))
      (fun x => 1 + min (c x) (f x)) := by
  have away : ∀ᵐ p : Point ∂volume, p.1 ≠ -1 := by
    rw [ae_iff]
    have plane : {p : Point | ¬ p.1 ≠ -1} =
        ({-1} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by ext p; simp
    rw [plane, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  filter_upwards [away] with p hp
  have left : -1 ≤ p.1 ↔ -1 < p.1 := ⟨fun h => lt_of_le_of_ne h hp.symm, le_of_lt⟩
  apply propext
  refine (mem_overlap c f p).trans ?_
  change (_ ∧ _ ∧ _) ↔ p.1 ∈ Ioc (-1 : ℝ) 1 ∧ _ ∧ _
  simp only [mem_Icc, mem_Ioc, left]

theorem physical_width (c f : ℝ) :
    1 + min c f - max c f = 1 - |f - c| := by
  rcases le_total c f with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- Fubini on the actual chart intersection, including coincident and empty fibers. -/
theorem overlap_integral {c f m : ℝ → ℝ} (hc : Continuous c) (hf : Continuous f)
    (hm : Continuous m) (depth : ∀ x ∈ Ioc (-1 : ℝ) 1, |f x - c x| ≤ 1) :
    (∫ p in overlap c f, m p.1) = ∫ x in (-1 : ℝ)..1, m x * (1 - |f x - c x|) := by
  rw [setIntegral_congr_set (overlap_ae_fiberCell c f), integral_fiberCell (-1) 1
    (upper := fun x => 1 + min (c x) (f x)) (hc.max hf) (continuous_const.add (hc.min hf))
    hm (by norm_num)]
  · simp_rw [physical_width]
  · intro x hx
    linarith only [physical_width (c x) (f x), depth x hx]

/-- Either sign is admissible at a nominal zero. -/
def NominalSign (s g₀ : ℝ) : Prop := (s = 1 ∨ s = -1) ∧ s * g₀ = |g₀|

theorem directed_width {s : ℝ} (sign : s = 1 ∨ s = -1) (g : ℝ) :
    |g| - s * g = 2 * max 0 (-(s * g)) := by
  rcases sign with rfl | rfl <;> rcases le_total 0 g with h | h <;>
    simp [abs_of_nonneg, abs_of_nonpos, h, neg_nonpos.mpr, neg_nonneg.mpr] <;> linarith

theorem directed_envelope {s g₀ g η : ℝ} (sign : NominalSign s g₀) (gap : |g - g₀| ≤ η) :
    0 ≤ |g| - s * g ∧ |g| - s * g ≤ 2 * max 0 (η - |g₀|) := by
  rw [directed_width sign.1]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (max_le_max_left _ ?_) (by norm_num)⟩
  rw [← sign.2]
  rcases sign.1 with rfl | rfl <;> rcases abs_le.mp gap with ⟨l, u⟩ <;> linarith

/-- Signed excess of a formal branch over the actual ambient integral. The
branch is required to be integrable even if its nominal sign changes. -/
theorem branch_residual {c f m s : ℝ → ℝ} (hc : Continuous c) (hf : Continuous f)
    (hm : Continuous m) (depth : ∀ x ∈ Ioc (-1 : ℝ) 1, |f x - c x| ≤ 1)
    (sign : ∀ x ∈ Icc (-1 : ℝ) 1, s x = 1 ∨ s x = -1)
    (branch : IntervalIntegrable (fun x => m x * (1 - s x * (f x - c x))) volume (-1) 1) :
    (∫ x in (-1 : ℝ)..1, m x * (1 - s x * (f x - c x))) - (∫ p in overlap c f, m p.1) =
      ∫ x in (-1 : ℝ)..1, m x * (2 * max 0 (-(s x * (f x - c x)))) := by
  have actual : IntervalIntegrable (fun x => m x * (1 - |f x - c x|)) volume (-1) 1 :=
    (hm.mul (continuous_const.sub (hf.sub hc).abs)).intervalIntegrable _ _
  rw [overlap_integral hc hf hm depth, ← intervalIntegral.integral_sub branch actual]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  dsimp only
  rw [← directed_width (sign x hx)]
  ring

/-- A pointwise density bound in the chosen mode coordinates gives an
integrated absolute event allowance while the work itself remains signed. -/
theorem branch_envelope {c f m s g₀ K : ℝ → ℝ} {η : ℝ}
    (hc : Continuous c) (hf : Continuous f) (hm : Continuous m) (h₀ : Continuous g₀)
    (hK : Continuous K) (depth : ∀ x ∈ Ioc (-1 : ℝ) 1, |f x - c x| ≤ 1)
    (sign : ∀ x ∈ Icc (-1 : ℝ) 1, NominalSign (s x) (g₀ x))
    (gap : ∀ x ∈ Icc (-1 : ℝ) 1, |(f x - c x) - g₀ x| ≤ η)
    (density : ∀ x ∈ Icc (-1 : ℝ) 1, |m x| ≤ K x)
    (branch : IntervalIntegrable (fun x => m x * (1 - s x * (f x - c x))) volume (-1) 1) :
    |(∫ x in (-1 : ℝ)..1, m x * (1 - s x * (f x - c x))) - (∫ p in overlap c f, m p.1)| ≤
      ∫ x in (-1 : ℝ)..1, K x * (2 * max 0 (η - |g₀ x|)) := by
  have actual : IntervalIntegrable (fun x => m x * (1 - |f x - c x|)) volume (-1) 1 :=
    (hm.mul (continuous_const.sub (hf.sub hc).abs)).intervalIntegrable _ _
  rw [overlap_integral hc hf hm depth, ← intervalIntegral.integral_sub branch actual]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
  apply intervalIntegral.integral_mono_on (by norm_num) (branch.sub actual).abs
    ((hK.mul (continuous_const.mul (continuous_const.max (continuous_const.sub h₀.abs)))).intervalIntegrable _ _)
  intro x hx
  have e := directed_envelope (sign x hx) (gap x hx)
  rw [show m x * (1 - s x * (f x - c x)) - m x * (1 - |f x - c x|) =
    m x * (|f x - c x| - s x * (f x - c x)) by ring, abs_mul, abs_of_nonneg e.1]
  exact mul_le_mul (density x hx) e.2 e.1 ((abs_nonneg _).trans (density x hx))

/-- Unit-density branch work minus physical work for the perturbed quadratic
gap. The shared vertical offset may vary without affecting either width. -/
def quadraticExcess (offset b η : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, 1 - (b * x ^ 2 - η)) -
    ∫ _ in overlap (fun x => offset + x ^ 2) (fun x => offset + (1 + b) * x ^ 2 - η), (1 : ℝ)

theorem quadratic_excess_integral (offset : ℝ) {b η : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hη : η ∈ Icc (0 : ℝ) 1) :
    quadraticExcess offset b η = ∫ x in (-1 : ℝ)..1, 2 * max 0 (η - b * x ^ 2) := by
  have gap (x : ℝ) : (offset + (1 + b) * x ^ 2 - η) - (offset + x ^ 2) = b * x ^ 2 - η := by ring
  have depth (x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) 1) :
      |(offset + (1 + b) * x ^ 2 - η) - (offset + x ^ 2)| ≤ 1 := by
    rw [gap, abs_le]
    have square := sq_le_sq' (by linarith only [hx.1] : -(1 : ℝ) ≤ x) hx.2
    have upper := mul_le_mul_of_nonneg_left square hb.1
    constructor <;> nlinarith only [upper, hb.2, hη.1, hη.2, mul_nonneg hb.1 (sq_nonneg x)]
  have step := branch_residual (m := fun _ => 1) (s := fun _ => 1)
    (c := fun x => offset + x ^ 2) (f := fun x => offset + (1 + b) * x ^ 2 - η)
    (by fun_prop) (by fun_prop) continuous_const depth (fun _ _ => Or.inl rfl)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa only [quadraticExcess, gap, one_mul, neg_sub] using step

private theorem quadratic_moment (b η r : ℝ) :
    (∫ x in (-r)..r, 2 * (η - b * x ^ 2)) = 4 * η * r - 4 * b * r ^ 3 / 3 := by
  have quad : IntervalIntegrable (fun x : ℝ => b * x ^ 2) volume (-r) r :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) quad,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  ring

private theorem core_moment (b η r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hcore : b * r ^ 2 ≤ η) :
    (∫ x in (-r)..r, 2 * max 0 (η - b * x ^ 2)) = 4 * η * r - 4 * b * r ^ 3 / 3 := by
  rw [← quadratic_moment]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith : -r ≤ r)] at hx
  have bound := (mul_le_mul_of_nonneg_left (sq_le_sq' hx.1 hx.2) hb).trans hcore
  dsimp only
  rw [max_eq_right (sub_nonneg.mpr bound)]

private theorem restrict_pocket {b η r : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hb : 0 ≤ b) (hr : r ∈ Icc (0 : ℝ) 1) (root : b * r ^ 2 = η) :
    (∫ x in (-1 : ℝ)..1, w x * max 0 (η - b * x ^ 2)) =
      ∫ x in (-r)..r, w x * (η - b * x ^ 2) := by
  let F := fun x : ℝ => w x * max 0 (η - b * x ^ 2)
  have cont : Continuous F := by dsimp [F]; fun_prop
  have outside (x : ℝ) (hx : r ≤ |x|) : F x = 0 := by
    have square : r ^ 2 ≤ x ^ 2 := (sq_le_sq).mpr (by simpa [abs_of_nonneg hr.1] using hx)
    have bound := mul_le_mul_of_nonneg_left square hb
    simp [F, max_eq_left (show η - b * x ^ 2 ≤ 0 by linarith only [bound, root])]
  have zero (a d : ℝ) (had : a ≤ d) (h : ∀ x ∈ Icc a d, r ≤ |x|) : (∫ x in a..d, F x) = 0 := by
    calc
      _ = ∫ _ in a..d, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le had]
        exact fun x hx => outside x (h x hx)
      _ = _ := by simp
  have left := zero (-1) (-r) (by linarith [hr.2]) (fun x hx => by linarith only [hx.2, neg_le_abs x])
  have right := zero r 1 hr.2 (fun x hx => hx.1.trans (le_abs_self x))
  change (∫ x in (-1 : ℝ)..1, F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (-1) r)
    (cont.intervalIntegrable r 1), ← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (-1) (-r)) (cont.intervalIntegrable (-r) r), left, right, zero_add, add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith [hr.1] : -r ≤ r)]
  intro x hx
  have bound := (mul_le_mul_of_nonneg_left (sq_le_sq' hx.1 hx.2) hb).trans root.le
  simp only [F, max_eq_right (sub_nonneg.mpr bound)]

/-- Resolved pocket. The nonnegative radius encodes the moving roots including
their collision at zero. -/
theorem quadratic_excess_resolved_radius (offset : ℝ) {b η r : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hη : η ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (root : b * r ^ 2 = η) :
    quadraticExcess offset b η = 8 * η * r / 3 := by
  rw [quadratic_excess_integral offset hb hη,
    restrict_pocket (w := fun _ => 2) continuous_const hb.1 hr root, quadratic_moment, ← root]
  ring

theorem quadratic_excess_resolved (offset : ℝ) {b η : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hη : 0 ≤ η) (inside : η ≤ b) :
    quadraticExcess offset b η = 8 * η * Real.sqrt (η / b) / 3 := by
  have ratio : 0 ≤ η / b := div_nonneg hη hb.le
  apply quadratic_excess_resolved_radius offset ⟨hb.le, hb₁⟩ ⟨hη, inside.trans hb₁⟩
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr ((div_le_one hb).mpr inside)⟩
  rw [Real.sq_sqrt ratio]
  field_simp

theorem quadratic_excess_saturated (offset : ℝ) {b η : ℝ} (hb : 0 ≤ b) (inside : b ≤ η)
    (hη : η ≤ 1) : quadraticExcess offset b η = 4 * η - 4 * b / 3 := by
  rw [quadratic_excess_integral offset ⟨hb, inside.trans hη⟩ ⟨hb.trans inside, hη⟩]
  simpa using core_moment b η 1 hb zero_le_one (by simpa using inside)

open Matrix Max.MixedPairing

/-- Physical moment of a pair of monomials of combined degree n. -/
def shearMoment (η : ℝ) (n : ℕ) : ℝ :=
  ∫ p in overlap (fun x => x ^ 2) (fun x => 2 * x ^ 2 - η), p.1 ^ n

private def symmetricMoment (n : ℕ) (r : ℝ) : ℝ :=
  (r ^ (n + 1) - (-r) ^ (n + 1)) / (n + 1)

private theorem monomial_integral (n : ℕ) (r : ℝ) :
    (∫ x in (-r)..r, x ^ n) = symmetricMoment n r := by
  simp [symmetricMoment, integral_pow]

private theorem quadratic_work {η : ℝ} (h : η ∈ Icc (0 : ℝ) 1) {m : ℝ → ℝ} (hm : Continuous m) :
    (∫ p in overlap (fun x => x ^ 2) (fun x => 2 * x ^ 2 - η), m p.1) =
      ∫ x in (-1 : ℝ)..1, m x * (1 - |x ^ 2 - η|) := by
  have gap (x : ℝ) : 2 * x ^ 2 - η - x ^ 2 = x ^ 2 - η := by ring
  rw [overlap_integral (m := m) (c := fun x => x ^ 2) (f := fun x => 2 * x ^ 2 - η)
    (by fun_prop) (by fun_prop) hm]
  · simp_rw [gap]
  · intro x hx
    rw [gap, abs_le]
    have square := sq_le_sq' (by linarith only [hx.1] : -(1 : ℝ) ≤ x) hx.2
    constructor <;> nlinarith only [square, h.1, h.2, sq_nonneg x]

private theorem physical_moment {η : ℝ} (h : η ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    shearMoment η n = ∫ x in (-1 : ℝ)..1, x ^ n * (1 - |x ^ 2 - η|) :=
  quadratic_work h (continuous_id.pow n)

private theorem polynomial_pocket (n : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, 2 * x ^ n * max 0 (r ^ 2 - x ^ 2)) =
      2 * r ^ 2 * symmetricMoment n r - 2 * symmetricMoment (n + 2) r := by
  have restricted := restrict_pocket (w := fun x => 2 * x ^ n) (η := r ^ 2) (b := 1)
    (by fun_prop) zero_le_one hr (one_mul _)
  simp only [one_mul] at restricted
  rw [restricted]
  have expanded (x : ℝ) : 2 * x ^ n * (r ^ 2 - x ^ 2) =
      (2 * r ^ 2) * x ^ n - 2 * x ^ (n + 2) := by rw [pow_add]; ring
  have int (k : ℝ) (j : ℕ) : IntervalIntegrable (fun x : ℝ => k * x ^ j) volume (-r) r :=
    (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _
  simp_rw [expanded]
  rw [intervalIntegral.integral_sub (int _ _) (int _ _)]
  simp only [intervalIntegral.integral_const_mul, monomial_integral]

private theorem moment_difference {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    shearMoment 0 n - shearMoment (r ^ 2) n =
      -r ^ 2 * symmetricMoment n 1 +
        (2 * r ^ 2 * symmetricMoment n r - 2 * symmetricMoment (n + 2) r) := by
  have hsq : r ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith only [sq_le_sq' (by linarith [hr.1] : -(1 : ℝ) ≤ r) hr.2]⟩
  have I (η : ℝ) : IntervalIntegrable (fun x : ℝ => x ^ n * (1-|x ^ 2 - η|)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [physical_moment (by norm_num : (0 : ℝ) ∈ Icc 0 1), physical_moment hsq,
    ← intervalIntegral.integral_sub (I 0) (I (r ^ 2))]
  calc
    _ = ∫ x in (-1 : ℝ)..1, (-r ^ 2) * x ^ n + 2 * x ^ n * max 0 (r ^ 2 - x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      have event := directed_width (s := 1) (Or.inl rfl) (x ^ 2 - r ^ 2)
      simp only [one_mul, neg_sub] at event
      rw [sub_zero, abs_of_nonneg (sq_nonneg x)]
      linear_combination x ^ n * event
    _ = _ := by
      have a : IntervalIntegrable (fun x : ℝ => (-r ^ 2) * x ^ n) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have b : IntervalIntegrable (fun x : ℝ => 2 * x ^ n * max 0 (r ^ 2 - x ^ 2)) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add a b, intervalIntegral.integral_const_mul, monomial_integral,
        polynomial_pocket n r hr]

/-- Fixed proposal at contact minus the true work, in the ordered basis (1,x)
on both parents. Every entry is defined from an ambient volume integral. -/
def twoModeExcess (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => shearMoment 0 (i.val + j.val) - shearMoment (r ^ 2) (i.val + j.val)

/-- Full-parent Gram of the same two monomials on an arbitrary shear image. -/
def twoModeGram (h : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ p in shearChart h '' shearReference, p.1 ^ (i.val + j.val)

/-- The reconstructed scalar component of a two-mode field. -/
def linearMode (v : Fin 2 → ℝ) (x : ℝ) : ℝ := v 0 + v 1 * x

private theorem linear_pair_integral {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (i e : Fin 2 → ℝ) :
    (∫ p in overlap (fun x => x ^ 2) (fun x => 2 * x ^ 2 - η), linearMode i p.1 * linearMode e p.1) =
      (i 0 * e 0) * shearMoment η 0 + (i 0 * e 1 + i 1 * e 0) * shearMoment η 1 +
        (i 1 * e 1) * shearMoment η 2 := by
  let w := fun x : ℝ => 1 - |x ^ 2 - η|
  have I (a : ℝ) (n : ℕ) : IntervalIntegrable (fun x => a * (x ^ n * w x)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by dsimp [w]; fun_prop) _ _
  rw [quadratic_work hη (m := fun x => linearMode i x * linearMode e x)
    (by unfold linearMode; fun_prop)]
  calc
    _ = ∫ x in (-1 : ℝ)..1, (i 0 * e 0) * (x ^ 0 * w x) +
        (i 0 * e 1 + i 1 * e 0) * (x ^ 1 * w x) + (i 1 * e 1) * (x ^ 2 * w x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [linearMode, w]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((I _ 0).add (I _ 1)) (I _ 2),
        intervalIntegral.integral_add (I _ 0) (I _ 1)]
      simp only [intervalIntegral.integral_const_mul, physical_moment hη]
      rfl

/-- Applying the matrix to arbitrary signed coefficients recovers the difference
of the two reconstructed-field work integrals in ambient volume. -/
theorem twoMode_fixed_action {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (i e : Fin 2 → ℝ) :
    mixed (twoModeExcess r) i e =
      (∫ p in overlap (fun x => x ^ 2) (fun x => 2 * x ^ 2), linearMode i p.1 * linearMode e p.1) -
      (∫ p in overlap (fun x => x ^ 2) (fun x => 2 * x ^ 2 - r ^ 2), linearMode i p.1 * linearMode e p.1) := by
  have hsq : r ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith only [sq_le_sq' (by linarith [hr.1] : -(1 : ℝ) ≤ r) hr.2]⟩
  have contact := linear_pair_integral (by norm_num : (0 : ℝ) ∈ Icc 0 1) i e
  simp only [sub_zero] at contact
  rw [contact, linear_pair_integral hsq]
  simp [mixed, twoModeExcess, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem twoMode_gram {h : ℝ → ℝ} (hh : Continuous h) :
    twoModeGram h = !![(2 : ℝ), 0; 0, 2 / 3] := by
  have moment (n : ℕ) : (∫ p in shearChart h '' shearReference, p.1 ^ n) = symmetricMoment n 1 := by
    have work := overlap_integral (m := fun x => x ^ n) hh hh (by fun_prop) (by simp)
    simpa [overlap, symmetricMoment, integral_pow] using work
  ext i j
  change (∫ p in shearChart h '' shearReference, p.1 ^ (i.val + j.val)) = _
  rw [moment]
  fin_cases i <;> fin_cases j <;> norm_num [symmetricMoment]

theorem twoMode_excess {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    twoModeExcess r = !![2 * (-r ^ 2 + 4 * r ^ 3 / 3), 0; 0, (2 / 3) * (-r ^ 2 + 4 * r ^ 5 / 5)] := by
  ext i j
  unfold twoModeExcess
  rw [moment_difference hr]
  fin_cases i <;> fin_cases j <;> norm_num [symmetricMoment] <;> ring

private theorem diag_mixed (a b : ℝ) (i e : Fin 2 → ℝ) :
    mixed !![a, 0; 0, b] i e = a * i 0 * e 0 + b * i 1 * e 1 := by
  simp [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

private theorem twoMode_coefficients {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    |-(r ^ 2) + 4 * r ^ 3 / 3| ≤ 9 / 40 ∧ |-(r ^ 2) + 4 * r ^ 5 / 5| ≤ 9 / 40 := by
  have r2 := pow_le_pow_left₀ hr.1 hr.2 2
  have r3 := pow_le_pow_left₀ hr.1 hr.2 3
  have r4 := pow_le_pow_left₀ hr.1 hr.2 4
  have factor : 0 ≤ 9 / 20 + 9 * r / 10 - r ^ 2 / 5 - 2 * r ^ 3 / 5 - 4 * r ^ 4 / 5 := by
    nlinarith only [hr.1, r2, r3, r4]
  have lower : -(9 / 40) ≤ -(r ^ 2) + 4 * r ^ 5 / 5 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) factor]
  have order : -(r ^ 2) + 4 * r ^ 5 / 5 ≤ -(r ^ 2) + 4 * r ^ 3 / 3 := by
    have h : 0 ≤ 4 / 3 - 4 * r ^ 2 / 5 := by linarith only [r2]
    nlinarith only [mul_nonneg (pow_nonneg hr.1 3) h]
  have upper : -(r ^ 2) + 4 * r ^ 3 / 3 ≤ 0 := by
    have h : 0 ≤ 1 - 4 * r / 3 := by linarith only [hr.2]
    nlinarith only [mul_nonneg (sq_nonneg r) h]
  exact ⟨abs_le.mpr ⟨lower.trans order, by linarith⟩, abs_le.mpr ⟨lower, by linarith⟩⟩

/-- Both physical parent Grams and every signed mixed moment are integrated
before applying the uniform action bound. -/
theorem twoMode_fixed_bound {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    UniformBound (twoModeExcess r) (twoModeGram (fun x => x ^ 2))
      (twoModeGram (fun x => 2 * x ^ 2 - r ^ 2)) ((9 / 40 : ℝ) ^ 2) := by
  rw [twoMode_excess ⟨hr.1, by linarith [hr.2]⟩, twoMode_gram (by fun_prop : Continuous (fun x : ℝ => x ^ 2)),
    twoMode_gram (by fun_prop : Continuous (fun x : ℝ => 2 * x ^ 2 - r ^ 2))]
  intro i e
  simp only [energy, diag_mixed]
  let a := -r ^ 2 + 4 * r ^ 3 / 3
  let b := -r ^ 2 + 4 * r ^ 5 / 5
  have c := twoMode_coefficients hr
  have sa : a ^ 2 ≤ (9 / 40 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp c.1).1 (abs_le.mp c.1).2
  have sb : b ^ 2 ≤ (9 / 40 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp c.2).1 (abs_le.mp c.2).2
  let GI := 2 * (i 0) ^ 2 + 2 / 3 * (i 1) ^ 2
  have positive : 0 ≤ GI := by dsimp [GI]; positivity
  calc
    _ ≤ GI * (2 * a ^ 2 * (e 0) ^ 2 + 2 / 3 * b ^ 2 * (e 1) ^ 2) := by
      change (2 * a * i 0 * e 0 + (2 / 3 * b) * i 1 * e 1) ^ 2 ≤ _
      dsimp only [GI]
      nlinarith only [sq_nonneg (i 0 * b * e 1 - i 1 * a * e 0)]
    _ ≤ GI * ((9 / 40 : ℝ) ^ 2 * (2 * (e 0) ^ 2 + 2 / 3 * (e 1) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ positive
      nlinarith only [mul_le_mul_of_nonneg_right sa (sq_nonneg (e 0)),
        mul_le_mul_of_nonneg_right sb (sq_nonneg (e 1))]
    _ = _ := by dsimp [GI]; ring


end

end Max.UncertainShearWork

/-- info: 'Max.UncertainShearWork.mem_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.mem_overlap

/-- info: 'Max.UncertainShearWork.overlap_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.overlap_integral

/-- info: 'Max.UncertainShearWork.directed_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.directed_envelope

/-- info: 'Max.UncertainShearWork.branch_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.branch_residual

/-- info: 'Max.UncertainShearWork.branch_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.branch_envelope

/-- info: 'Max.UncertainShearWork.quadratic_excess_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.quadratic_excess_resolved

/-- info: 'Max.UncertainShearWork.quadratic_excess_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.quadratic_excess_saturated

/-- info: 'Max.UncertainShearWork.twoMode_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.twoMode_gram

/-- info: 'Max.UncertainShearWork.twoMode_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.twoMode_excess

/-- info: 'Max.UncertainShearWork.twoMode_fixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.twoMode_fixed_bound

/-- info: 'Max.UncertainShearWork.twoMode_fixed_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UncertainShearWork.twoMode_fixed_action
