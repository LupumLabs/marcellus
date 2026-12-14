import Mhd.Hall.Layer.Resistance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Dual flux on a periodic chain

Cell i has width ε and reciprocal profile ρ i in the unit coordinate s.
The flux q i enters cell i and q (i + 1) leaves it. Loads are integrated
over cells, so a density b supplies the load ε b.
-/

namespace Mhd.HallLayer.DualFlux

open Finset MeasureTheory Resistance

def corrected (left right : ℕ → ℝ) (i : ℕ) : ℝ := right i + left (i + 1)

/-- Assemble both cell endpoints at each periodic face. -/
theorem sum_corrected_mul {N : ℕ} {left : ℕ → ℝ} (right : ℕ → ℝ) {q : ℕ → ℝ}
    (hl : left N = left 0) (hq : q N = q 0) :
    ∑ i ∈ range N, (left i * q i + right i * q (i + 1)) =
      ∑ i ∈ range N, corrected left right i * q (i + 1) := by
  have ht := sum_range_sub (fun i ↦ left i * q i) N
  rw [sum_sub_distrib, hl, hq, sub_self] at ht
  simp only [corrected, add_mul, sum_add_distrib, sub_eq_zero.mp ht, add_comm]

noncomputable section

def left (ε : ℝ) (ρ : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  ε * ∫ s in (0 : ℝ)..1, ρ i s * (1 - s)

def right (ε : ℝ) (ρ : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  ε * ∫ s in (0 : ℝ)..1, ρ i s * s

def gamma (ε : ℝ) (ρ : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  ε * ∫ s in (0 : ℝ)..1, ρ i s * (s * (1 - s))

def affine (q : ℕ → ℝ) (i : ℕ) (s : ℝ) : ℝ := (1 - s) * q i + s * q (i + 1)

def gauge (N : ℕ) (ε : ℝ) (ρ : ℕ → ℝ → ℝ) (q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ε * ∫ s in (0 : ℝ)..1, ρ i s * affine q i s

def pairing (N : ℕ) (ε : ℝ) (ρ : ℕ → ℝ → ℝ) (q p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ε * ∫ s in (0 : ℝ)..1, ρ i s * (affine q i s * affine p i s)

variable {N i : ℕ} {ε c : ℝ} {ρ : ℕ → ℝ → ℝ} {f g u v q p : ℕ → ℝ}

private theorem cell_affine (hρ : IntervalIntegrable (ρ i) volume 0 1) (ε : ℝ) (q : ℕ → ℝ) :
    (ε * ∫ s in (0 : ℝ)..1, ρ i s * affine q i s) =
      left ε ρ i * q i + right ε ρ i * q (i + 1) := by
  have hl := hρ.mul_continuousOn (continuousOn_const (c := (1 : ℝ)) |>.sub continuousOn_id)
  have hr := hρ.mul_continuousOn continuousOn_id
  simp only [id_eq] at hl hr
  simp only [affine, mul_add, ← mul_assoc, left, right]
  rw [intervalIntegral.integral_add (hl.mul_const _) (hr.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

/-- The graph and affine periodicity conditions measure the same flux offset. -/
theorem gauge_eq (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0) (hq : q N = q 0) :
    gauge N ε ρ q = ∑ i ∈ range N, corrected (left ε ρ) (right ε ρ) i * q (i + 1) := by
  rw [← sum_corrected_mul _ hl hq]
  exact sum_congr rfl fun i hi ↦ cell_affine (hρ i (mem_range.mp hi)) ε q

theorem gauge_zero (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0)
    (hu : Solution N (corrected (left ε ρ) (right ε ρ)) f u q) :
    gauge N ε ρ q = 0 :=
  (gauge_eq hρ hl hu.flux_periodic).trans hu.sum_weighted_flux

/-- The divergence fixes differences, and the periodic gauge fixes the offset. -/
theorem gauge_unique (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0)
    (ht : 0 < ∑ i ∈ range N, corrected (left ε ρ) (right ε ρ) i)
    (hu : Solution N (corrected (left ε ρ) (right ε ρ)) f u q)
    (hp : p N = p 0) (hd : ∀ i < N, p i - p (i + 1) = f i)
    (hg : gauge N ε ρ p = 0) (j : ℕ) (hj : j ≤ N) :
    p j = q j := by
  have fixed (k : ℕ) (hk : k ≤ N) : p k - q k = p 0 - q 0 := by
    have heq : ∑ i ∈ range k, (p i - p (i + 1)) = ∑ i ∈ range k, (q i - q (i + 1)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := (mem_range.mp hi).trans_le hk
      rw [hd i hi', hu.divergence i hi']
    rw [sum_range_sub', sum_range_sub'] at heq
    linarith
  have h0 : (∑ i ∈ range N, corrected (left ε ρ) (right ε ρ) i) * (p 0 - q 0) = 0 := by
    rw [sum_mul]
    calc
      _ = ∑ i ∈ range N, corrected (left ε ρ) (right ε ρ) i * (p (i + 1) - q (i + 1)) :=
        sum_congr rfl fun i hi ↦ by rw [fixed (i + 1) (mem_range.mp hi)]
      _ = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← gauge_eq hρ hl hp, hg,
          hu.sum_weighted_flux, sub_self]
  exact sub_eq_zero.mp ((fixed j hj).trans ((mul_eq_zero.mp h0).resolve_left ht.ne'))

/-- Product of affine fluxes differs from interpolation of the product
by the cell bubble times the product of flux jumps. -/
private theorem cell_product (hρ : IntervalIntegrable (ρ i) volume 0 1)
    (ε : ℝ) (q p : ℕ → ℝ) :
    (ε * ∫ s in (0 : ℝ)..1, ρ i s * (affine q i s * affine p i s)) =
      left ε ρ i * (q i * p i) + right ε ρ i * (q (i + 1) * p (i + 1)) -
        gamma ε ρ i * (q i - q (i + 1)) * (p i - p (i + 1)) := by
  let t (j : ℕ) := q j * p j
  have heq (s : ℝ) : ρ i s * (affine q i s * affine p i s) =
      ρ i s * affine t i s - ρ i s * (s * (1 - s)) * (q i - q (i + 1)) * (p i - p (i + 1)) := by
    unfold affine t
    ring
  have ha : IntervalIntegrable (fun s ↦ ρ i s * affine t i s) volume 0 1 :=
    hρ.mul_continuousOn (by unfold affine; fun_prop)
  have hb : IntervalIntegrable (fun s ↦ ρ i s * (s * (1 - s))) volume 0 1 :=
    hρ.mul_continuousOn (by fun_prop)
  simp_rw [heq]
  rw [intervalIntegral.integral_sub ha ((hb.mul_const _).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    mul_sub, cell_affine hρ]
  simp only [gamma, t, mul_assoc]

theorem graph_pairing {r : ℕ → ℝ} (hu : Solution N r f u q) (hv : Solution N r g v p) :
    ∑ i ∈ range N, u i * g i = ∑ i ∈ range N, r i * (q (i + 1) * p (i + 1)) := by
  let w (i : ℕ) := u i * p i
  have hw : w N = w 0 := by simp only [w, hu.periodic, hv.flux_periodic]
  calc
    _ = ∑ i ∈ range N, (r i * (q (i + 1) * p (i + 1)) + (w i - w (i + 1))) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      simp only [w, ← hv.divergence i hi', sub_eq_iff_eq_add.mp (hu.gradient i hi')]
      ring
    _ = _ := by rw [sum_add_distrib, sum_range_sub', hw, sub_self, add_zero]

/-- The graph inverse minus the affine flux pairing for integrated loads. -/
theorem inverse_bilinear_eq (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0)
    (hu : Solution N (corrected (left ε ρ) (right ε ρ)) f u q)
    (hv : Solution N (corrected (left ε ρ) (right ε ρ)) g v p) :
    (∑ i ∈ range N, u i * g i) - pairing N ε ρ q p =
      ∑ i ∈ range N, gamma ε ρ i * f i * g i := by
  have hp : q N * p N = q 0 * p 0 := by rw [hu.flux_periodic, hv.flux_periodic]
  rw [graph_pairing hu hv, ← sum_corrected_mul _ (q := fun i ↦ q i * p i) hl hp,
    pairing, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [cell_product (hρ i hi'), hu.divergence i hi', hv.divergence i hi', sub_sub_cancel]

/-- In density variables each of the two jumps contributes one factor of ε. -/
theorem inverse_density_eq (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0)
    (hu : Solution N (corrected (left ε ρ) (right ε ρ)) (fun i ↦ ε * f i) u q)
    (hv : Solution N (corrected (left ε ρ) (right ε ρ)) (fun i ↦ ε * g i) v p) :
    ε * (∑ i ∈ range N, u i * g i) - pairing N ε ρ q p =
      ε ^ 2 * ∑ i ∈ range N, gamma ε ρ i * f i * g i := by
  have h := inverse_bilinear_eq hρ hl hu hv
  simp_rw [show ∀ i, u i * (ε * g i) = ε * (u i * g i) from fun i ↦ by ring,
    show ∀ i, gamma ε ρ i * (ε * f i) * (ε * g i) = ε ^ 2 * (gamma ε ρ i * f i * g i)
      from fun i ↦ by ring, ← mul_sum] at h
  exact h

private theorem cell_bounds {w : ℝ → ℝ} {a b : ℝ} (hε : 0 ≤ ε)
    (hw : IntervalIntegrable w volume 0 1) (hb : ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ w s ∧ w s ≤ b) :
    ε * a ≤ (ε * ∫ s in (0 : ℝ)..1, w s) ∧ (ε * ∫ s in (0 : ℝ)..1, w s) ≤ ε * b := by
  have hlo := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_const (c := a)) hw (fun s hs ↦ (hb s hs).1)
  have hhi := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    hw (intervalIntegrable_const (c := b)) (fun s hs ↦ (hb s hs).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hlo hhi
  exact ⟨mul_le_mul_of_nonneg_left hlo hε, mul_le_mul_of_nonneg_left hhi hε⟩

/-- Adjacent reciprocal profiles contribute a convex combination. -/
theorem corrected_bounds {a b : ℝ} (hε : 0 ≤ ε)
    (hi : IntervalIntegrable (ρ i) volume 0 1)
    (hj : IntervalIntegrable (ρ (i + 1)) volume 0 1)
    (bi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ b)
    (bj : ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ (i + 1) s ∧ ρ (i + 1) s ≤ b) :
    ε * a ≤ corrected (left ε ρ) (right ε ρ) i ∧
      corrected (left ε ρ) (right ε ρ) i ≤ ε * b := by
  have hr : IntervalIntegrable (fun s ↦ ρ i s * s) volume 0 1 :=
    hi.mul_continuousOn continuousOn_id
  have hl : IntervalIntegrable (fun s ↦ ρ (i + 1) s * (1 - s)) volume 0 1 :=
    hj.mul_continuousOn (by fun_prop)
  rw [corrected, right, left, ← mul_add, ← intervalIntegral.integral_add hr hl]
  refine cell_bounds hε (hr.add hl) fun s hs ↦ ?_
  have hs' := sub_nonneg.mpr hs.2.le
  constructor
  · exact le_trans (le_of_eq (show a = a * s + a * (1 - s) by ring))
      (add_le_add (mul_le_mul_of_nonneg_right (bi s hs).1 hs.1.le)
        (mul_le_mul_of_nonneg_right (bj s hs).1 hs'))
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_right (bi s hs).2 hs.1.le)
      (mul_le_mul_of_nonneg_right (bj s hs).2 hs')) (le_of_eq (by ring))

/-- Summing the corrected links gives the total raw resistance. -/
theorem total_eq (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0) :
    ∑ i ∈ range N, corrected (left ε ρ) (right ε ρ) i =
      ∑ i ∈ range N, ε * ∫ s in (0 : ℝ)..1, ρ i s := by
  simpa only [gauge, affine, mul_one, sub_add_cancel] using
    (gauge_eq hρ hl (q := fun _ ↦ 1) rfl).symm

theorem gamma_bounds (hε : 0 ≤ ε) (hc : 0 < c)
    (hi : IntervalIntegrable (ρ i) volume 0 1)
    (hb : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ i s ∧ ρ i s ≤ 1 / c) :
    0 ≤ gamma ε ρ i ∧ gamma ε ρ i ≤ ε / (4 * c) := by
  have hw : IntervalIntegrable (fun s ↦ ρ i s * (s * (1 - s))) volume 0 1 :=
    hi.mul_continuousOn (by fun_prop)
  have h := cell_bounds (a := 0) (b := (1 / c) * (1 / 4)) hε hw (by
    intro s hs
    have hs' := mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)
    exact ⟨mul_nonneg (hb s hs).1 hs', mul_le_mul (hb s hs).2
      (by nlinarith [sq_nonneg (s - 1 / 2)]) hs' (by positivity)⟩)
  rw [mul_zero, show ε * (1 / c * (1 / 4)) = ε / (4 * c) by rw [div_mul_eq_div_div]; ring] at h
  exact h

/-- The upper bound uses the uniform mass ε times the squared density sum. -/
theorem inverse_quadratic_bounds (hε : 0 ≤ ε) (hc : 0 < c)
    (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hb : ∀ i < N, ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    (hl : left ε ρ N = left ε ρ 0)
    (hu : Solution N (corrected (left ε ρ) (right ε ρ)) (fun i ↦ ε * f i) u q) :
    0 ≤ ε * (∑ i ∈ range N, u i * f i) - pairing N ε ρ q q ∧
      ε * (∑ i ∈ range N, u i * f i) - pairing N ε ρ q q ≤
        ε ^ 2 / (4 * c) * (ε * ∑ i ∈ range N, f i ^ 2) := by
  rw [inverse_density_eq hρ hl hu hu]
  have hγ (i : ℕ) (hi : i ∈ range N) :=
    gamma_bounds hε hc (hρ i (mem_range.mp hi)) (hb i (mem_range.mp hi))
  constructor
  · refine mul_nonneg (sq_nonneg _) (sum_nonneg fun i hi ↦ ?_)
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hγ i hi).1 (sq_nonneg _)
  · calc
      _ ≤ ε ^ 2 * (ε / (4 * c) * ∑ i ∈ range N, f i ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [mul_sum]
        refine sum_le_sum fun i hi ↦ ?_
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (hγ i hi).2 (sq_nonneg _)
      _ = _ := by ring

end

end Mhd.HallLayer.DualFlux
