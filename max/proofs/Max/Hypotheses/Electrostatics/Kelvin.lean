import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Tactic.FieldSimp

/-! # Kelvin inversion at a Coulomb site

Use unit radius and index the center by `none`. The surviving sources have
potential `dist x (p none) * potential p q x - q none` at the inverted point.
At an exceptional point both the image field and the image weight sum vanish
exactly when the original potential vanishes. Otherwise one must add
a charge equal to the negative of that potential at the center.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def potential [Fintype ι] (p : ι → V) (q : ι → ℝ) (x : V) : ℝ :=
  ∑ i, q i / dist x (p i)

def sites (p : Option ι → V) (i : ι) : V :=
  inversion (p none) 1 (p (some i))

def charges (p : Option ι → V) (q : Option ι → ℝ) (i : ι) : ℝ :=
  q (some i) / dist (p (some i)) (p none)

variable {p : Option ι → V} {q : Option ι → ℝ} {x : V}

theorem sites_injective (hp : Function.Injective p) : Function.Injective (sites p) :=
  (inversion_injective (p none) one_ne_zero).comp (hp.comp (Option.some_injective ι))

theorem sites_ne_center (hp : Function.Injective p) (i : ι) : sites p i ≠ p none :=
  (inversion_eq_center one_ne_zero).not.mpr (hp.ne (Option.some_ne_none i))

omit [InnerProductSpace ℝ V] in
theorem charges_ne_zero (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : ι) :
    charges p q i ≠ 0 :=
  div_ne_zero (hq _) (dist_ne_zero.mpr (hp.ne (Option.some_ne_none i)))

theorem weight_image (hp : Function.Injective p) (away : ∀ i, x ≠ p i) (i : ι) :
    weight (sites p) (charges p q) (inversion (p none) 1 x) i =
      dist x (p none) ^ 3 * (dist (p (some i)) (p none) ^ 2 * weight p q x (some i)) := by
  have hi := hp.ne (Option.some_ne_none i)
  rw [weight, sites, charges, dist_inversion_inversion (away none) hi, weight]
  have ha := dist_ne_zero.mpr (away none)
  have hb := dist_ne_zero.mpr hi
  have hc := dist_ne_zero.mpr (away (some i))
  field_simp

section Removal

variable [Fintype ι]

/-- The source at the center becomes a constant, which must be subtracted
when computing the physical potential of the surviving sources. -/
theorem potential_image (hp : Function.Injective p) (away : ∀ i, x ≠ p i) :
    potential (sites p) (charges p q) (inversion (p none) 1 x) =
      dist x (p none) * potential p q x - q none := by
  have ha := dist_ne_zero.mpr (away none)
  rw [potential, potential, Fintype.sum_option (fun i => q i / dist x (p i)), mul_add,
    mul_div_cancel₀ _ ha, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hp.ne (Option.some_ne_none i)
  rw [sites, charges, dist_inversion_inversion (away none) hi]
  have hb := dist_ne_zero.mpr hi
  have hc := dist_ne_zero.mpr (away (some i))
  field_simp

/-- At an exceptional point the weighted second moment is independent of
the choice of origin. Taking the origin at the point gives its potential. -/
theorem second_moment {s : ι → V} {t : ι → ℝ} (hx : Exceptional s t x) (a : V) :
    ∑ i, dist (s i) a ^ 2 * weight s t x i = potential s t x := by
  have expand (i : ι) :
      dist (s i) a ^ 2 * weight s t x i =
        ‖x - a‖ ^ 2 * weight s t x i -
          2 * inner ℝ (x - a) (weight s t x i • (x - s i)) + t i / dist x (s i) := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_left a (s i) x, norm_sub_sq_real,
      real_inner_smul_right, ← dist_eq_norm x (s i), weight]
    have hi := dist_ne_zero.mpr (hx.1.1 i)
    field_simp
  have he := hx.1.2
  unfold field at he
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← inner_sum, hx.2, mul_zero, he, inner_zero_right, sub_zero, zero_add, potential]

theorem sum_weight_image (hp : Function.Injective p) (hx : Exceptional p q x) :
    ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i =
      dist x (p none) ^ 3 * potential p q x := by
  rw [← second_moment hx (p none), Fintype.sum_option]
  simp only [weight_image hp hx.1.1, dist_self, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_add, Finset.mul_sum]

private theorem moment_image (hp : Function.Injective p) (hx : Exceptional p q x) :
    ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i • (sites p i - p none) =
      0 := by
  have moment : ∑ i, weight p q x i • (p i - p none) = 0 := by
    obtain ⟨_, hs, hm⟩ := (exceptional_iff ..).mp hx
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, hm, zero_smul, sub_zero]
  rw [Fintype.sum_option, sub_self, smul_zero, zero_add] at moment
  have scale (i : ι) :
      weight (sites p) (charges p q) (inversion (p none) 1 x) i • (sites p i - p none) =
        dist x (p none) ^ 3 • (weight p q x (some i) • (p (some i) - p none)) := by
    have hi := dist_ne_zero.mpr (hp.ne (Option.some_ne_none i))
    have inv := inversion_vsub_center (p none) 1 (p (some i))
    rw [vsub_eq_sub, vsub_eq_sub] at inv
    rw [weight_image hp hx.1.1, sites, inv, smul_smul, smul_smul]
    congr 1
    field_simp
  simp only [scale, ← Finset.smul_sum, moment, smul_zero]

/-- At an exceptional point the surviving field is purely radial. -/
theorem field_image (hp : Function.Injective p) (hx : Exceptional p q x) :
    field (sites p) (charges p q) (inversion (p none) 1 x) =
      (dist x (p none) ^ 3 * potential p q x) • (inversion (p none) 1 x - p none) := by
  have hm := moment_image hp hx
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hm
  rw [field_eq, sub_eq_zero.mp hm, sum_weight_image hp hx, smul_sub]

theorem transfer (hp : Function.Injective p) (hx : Exceptional p q x)
    (hU : potential p q x = 0) :
    Exceptional (sites p) (charges p q) (inversion (p none) 1 x) ∧
      potential (sites p) (charges p q) (inversion (p none) 1 x) = -q none := by
  refine ⟨⟨⟨fun i => (inversion_injective _ one_ne_zero).ne (hx.1.1 (some i)), ?_⟩, ?_⟩, ?_⟩
  · rw [field_image hp hx, hU, mul_zero, zero_smul]
  · rw [sum_weight_image hp hx, hU, mul_zero]
  · rw [potential_image hp hx.1.1, hU, mul_zero, zero_sub]

/-- Omitting the correcting charge at a nonzero potential loses even
ordinary equilibrium. -/
theorem field_image_ne_zero (hp : Function.Injective p) (hx : Exceptional p q x)
    (hU : potential p q x ≠ 0) :
    field (sites p) (charges p q) (inversion (p none) 1 x) ≠ 0 := by
  rw [field_image hp hx]
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1 none))) hU)
    (sub_ne_zero.mpr ((inversion_eq_center one_ne_zero).not.mpr (hx.1.1 none)))

theorem transfer_iff (hp : Function.Injective p) (hx : Exceptional p q x) :
    Exceptional (sites p) (charges p q) (inversion (p none) 1 x) ↔ potential p q x = 0 := by
  exact ⟨fun hy => by_contra fun h => field_image_ne_zero hp hx h hy.1.2,
    fun h => (transfer hp hx h).1⟩

/-- Reindex the surviving sites so that `e none` is the next inversion
center. No such choice yields a second uncorrected equilibrium. -/
theorem no_second_removal {κ : Type*} [Fintype κ] (e : Option κ ≃ ι)
    (hp : Function.Injective p) (hx : Exceptional p q x)
    (hU : potential p q x = 0) (hq : q none ≠ 0) :
    let s := sites p ∘ e
    let t := charges p q ∘ e
    let y := inversion (p none) 1 x
    ¬ Equilibrium (sites s) (charges s t) (inversion (s none) 1 y) := by
  obtain ⟨hy, hu⟩ := transfer hp hx hU
  let y := inversion (p none) 1 x
  have he : Exceptional (sites p ∘ e) (charges p q ∘ e) y := by
    refine ⟨⟨fun i => hy.1.1 (e i), ?_⟩, ?_⟩
    · exact (e.sum_comp (fun i => weight (sites p) (charges p q) y i •
        (y - sites p i))).trans hy.1.2
    · exact (e.sum_comp (weight (sites p) (charges p q) y)).trans hy.2
  have hu' : potential (sites p ∘ e) (charges p q ∘ e) y = -q none :=
    (e.sum_comp (fun i => charges p q i / dist y (sites p i))).trans hu
  exact fun h => field_image_ne_zero ((sites_injective hp).comp e.injective) he
    (hu'.trans_ne (neg_ne_zero.mpr hq)) h.2

end Removal

/-- Keeping the center as a source preserves the original index type. -/
def correctedSites (p : Option ι → V) : Option ι → V :=
  inversion (p none) 1 ∘ p

/-- A correction for level `C` has charge `-C` at the center. -/
def correctedCharges (p : Option ι → V) (q : Option ι → ℝ) (C : ℝ) (i : Option ι) : ℝ :=
  i.elim (-C) (charges p q)

theorem correctedSites_injective (hp : Function.Injective p) :
    Function.Injective (correctedSites p) :=
  (inversion_injective _ one_ne_zero).comp hp

omit [InnerProductSpace ℝ V] in
theorem correctedCharges_ne_zero (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {C : ℝ} (hc : C ≠ 0) (i : Option ι) : correctedCharges p q C i ≠ 0 := by
  cases i with
  | none => exact neg_ne_zero.mpr hc
  | some i => exact charges_ne_zero hp hq i

private theorem center_weight (p : Option ι → V) (q : Option ι → ℝ) (C : ℝ) (x : V) :
    weight (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) none =
      -(dist x (p none) ^ 3 * C) := by
  change -C / dist (inversion (p none) 1 x) (inversion (p none) 1 (p none)) ^ 3 = _
  rw [inversion_self, dist_inversion_center, one_pow, one_div, inv_pow, div_inv_eq_mul,
    neg_mul, mul_comm]

variable [Fintype ι] {C : ℝ}

theorem potential_corrected (hp : Function.Injective p) (away : ∀ i, x ≠ p i) (C : ℝ) :
    potential (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) =
      dist x (p none) * (potential p q x - C) - q none := by
  rw [potential, Fintype.sum_option]
  change -C / dist (inversion (p none) 1 x) (inversion (p none) 1 (p none)) +
    potential (sites p) (charges p q) _ = _
  rw [inversion_self, dist_inversion_center, one_pow, one_div, div_inv_eq_mul,
    potential_image hp away]
  ring

theorem sum_weight_corrected (hp : Function.Injective p) (hx : Exceptional p q x) (C : ℝ) :
    ∑ i, weight (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) i =
      dist x (p none) ^ 3 * (potential p q x - C) := by
  rw [Fintype.sum_option, center_weight]
  change _ + ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i = _
  rw [sum_weight_image hp hx, mul_sub, neg_add_eq_sub]

theorem field_corrected (hp : Function.Injective p) (hx : Exceptional p q x) (C : ℝ) :
    field (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) =
      (dist x (p none) ^ 3 * (potential p q x - C)) • (inversion (p none) 1 x - p none) := by
  rw [field, Fintype.sum_option, center_weight]
  change _ • (_ - inversion (p none) 1 (p none)) +
    field (sites p) (charges p q) (inversion (p none) 1 x) = _
  rw [inversion_self, field_image hp hx, ← add_smul, neg_add_eq_sub, mul_sub]

theorem transfer_corrected (hp : Function.Injective p) (hx : Exceptional p q x)
    (hU : potential p q x = C) :
    Exceptional (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) ∧
      potential (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) =
        -q none := by
  refine ⟨⟨⟨fun i => (inversion_injective _ one_ne_zero).ne (hx.1.1 i), ?_⟩, ?_⟩, ?_⟩
  · rw [field_corrected hp hx, hU, sub_self, mul_zero, zero_smul]
  · rw [sum_weight_corrected hp hx, hU, sub_self, mul_zero]
  · rw [potential_corrected hp hx.1.1, hU, sub_self, mul_zero, zero_sub]

/-- The correction is forced by the exceptional scalar equation. -/
theorem transfer_corrected_iff (hp : Function.Injective p) (hx : Exceptional p q x) :
    Exceptional (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) ↔
      potential p q x = C := by
  refine ⟨fun hy => ?_, fun h => (transfer_corrected hp hx h).1⟩
  have hs := hy.2
  rw [sum_weight_corrected hp hx] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
    (pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1 none))))

end
end Max.Hypotheses.Electrostatics.Kelvin
