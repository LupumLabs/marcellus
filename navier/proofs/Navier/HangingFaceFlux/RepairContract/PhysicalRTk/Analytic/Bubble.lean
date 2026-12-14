import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-! Squared bubbles on an interval. `bubble l u q` is `(t-l)²(u-t)² q(t)` on `[l,u]` and `0` off
it. It is `C¹` on `ℝ` for all `l, u` and every real polynomial `q` (`bubble_contDiff`), so tensor
products of bubbles are admissible globally `C¹` scalar tests. The unsquared bubble `t(1-t)`
extended by zero is not `C¹` (`unsquared_bubble_not_contDiff`). A polynomial whose square has zero
integral against `(t-l)²(u-t)²` on `[l,u]`, `l < u`, is zero (`eq_zero_of_bubble_sq`); so the
moments `bubbleMoment n = ∫₀¹ tⁿ t²(1-t)² dt` form injective Hankel forms in one and two variables
(`bubbleMoment_injective`, `bubbleMoment_injective₂`), for every size. -/

open Set Polynomial Finset MeasureTheory
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

noncomputable section

/-- `(t-l)²(u-t)² q(t)` on `[l,u]`, zero elsewhere. -/
def bubble (l u : ℝ) (q : ℝ[X]) (t : ℝ) : ℝ :=
  if t ∈ Icc l u then (t - l) ^ 2 * (u - t) ^ 2 * q.eval t else 0

/-- The polynomial piece of a bubble. -/
def bubblePiece (l u : ℝ) (q : ℝ[X]) (t : ℝ) : ℝ := (t - l) ^ 2 * (u - t) ^ 2 * q.eval t

/-- The derivative of the polynomial piece. -/
def bubblePieceDeriv (l u : ℝ) (q : ℝ[X]) (t : ℝ) : ℝ :=
  2 * (t - l) * (u - t) ^ 2 * q.eval t - 2 * (t - l) ^ 2 * (u - t) * q.eval t +
    (t - l) ^ 2 * (u - t) ^ 2 * (Polynomial.derivative q).eval t

theorem hasDerivAt_bubblePiece (l u : ℝ) (q : ℝ[X]) (t : ℝ) :
    HasDerivAt (bubblePiece l u q) (bubblePieceDeriv l u q t) t := by
  have h1 := ((hasDerivAt_id' t).sub_const l).fun_pow 2
  have h2 := ((hasDerivAt_id' t).const_sub u).fun_pow 2
  have h := (h1.fun_mul h2).fun_mul (q.hasDerivAt t)
  refine HasDerivAt.congr_deriv (f := bubblePiece l u q) h ?_
  unfold bubblePieceDeriv
  norm_num
  ring

theorem bubblePiece_left (l u : ℝ) (q : ℝ[X]) : bubblePiece l u q l = 0 := by
  simp [bubblePiece]

theorem bubblePiece_right (l u : ℝ) (q : ℝ[X]) : bubblePiece l u q u = 0 := by
  simp [bubblePiece]

theorem bubblePieceDeriv_left (l u : ℝ) (q : ℝ[X]) : bubblePieceDeriv l u q l = 0 := by
  simp [bubblePieceDeriv]

theorem bubblePieceDeriv_right (l u : ℝ) (q : ℝ[X]) : bubblePieceDeriv l u q u = 0 := by
  simp [bubblePieceDeriv]

theorem bubble_eq_piece {l u : ℝ} (q : ℝ[X]) {t : ℝ} (ht : t ∈ Icc l u) :
    bubble l u q t = bubblePiece l u q t := if_pos ht

/-- A bubble vanishes at and left of `l`. -/
theorem bubble_of_le {l u t : ℝ} (q : ℝ[X]) (ht : t ≤ l) : bubble l u q t = 0 := by
  unfold bubble
  split_ifs with h
  · rw [le_antisymm ht h.1]; simp
  · rfl

/-- A bubble vanishes at and right of `u`. -/
theorem bubble_of_ge {l u t : ℝ} (q : ℝ[X]) (ht : u ≤ t) : bubble l u q t = 0 := by
  unfold bubble
  split_ifs with h
  · rw [le_antisymm h.2 ht]; simp
  · rfl

theorem bubble_eq_zero {l u t : ℝ} (q : ℝ[X]) (ht : t ≤ l ∨ u ≤ t) : bubble l u q t = 0 :=
  ht.elim (bubble_of_le q) (bubble_of_ge q)

private theorem bubble_eq_zero_of_le_left {l u : ℝ} (q : ℝ[X]) (hlu : u ≤ l) (t : ℝ) :
    bubble l u q t = 0 := by
  rcases le_total t l with h | h
  · exact bubble_of_le q h
  · exact bubble_of_ge q (hlu.trans h)

/-- Bubbles are `C¹` on `ℝ`, for all endpoints and every polynomial factor. -/
theorem bubble_contDiff (l u : ℝ) (q : ℝ[X]) : ContDiff ℝ 1 (bubble l u q) := by
  rcases le_or_gt u l with hlu | hlu
  · have : bubble l u q = fun _ => 0 := funext (bubble_eq_zero_of_le_left q hlu)
    rw [this]
    exact contDiff_const
  set D : ℝ → ℝ := fun t => bubblePieceDeriv l u q (max l (min u t)) with hD
  have hderiv : ∀ t, HasDerivAt (bubble l u q) (D t) t := by
    intro t
    rcases lt_trichotomy t l with htl | rfl | htl
    · have hc : max l (min u t) = l := max_eq_left (min_le_of_right_le htl.le)
      simp only [hD, hc, bubblePieceDeriv_left]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds htl] with s hs using bubble_of_le q (le_of_lt hs)
    · have hc : max t (min u t) = t := max_eq_left (min_le_right _ _)
      simp only [hD, hc, bubblePieceDeriv_left]
      have hL : HasDerivWithinAt (bubble t u q) 0 (Iic t) t :=
        (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun s hs => bubble_of_le q hs)
          (bubble_of_le q le_rfl)
      have hR : HasDerivWithinAt (bubble t u q) 0 (Ici t) t := by
        have hp := (hasDerivAt_bubblePiece t u q t).hasDerivWithinAt (s := Ici t)
        rw [bubblePieceDeriv_left] at hp
        refine hp.congr_of_eventuallyEq ?_ (bubble_eq_piece q ⟨le_rfl, hlu.le⟩)
        filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds hlu), self_mem_nhdsWithin]
          with s hs hs' using bubble_eq_piece q ⟨hs', le_of_lt hs.2⟩
      simpa [Iic_union_Ici] using hL.union hR
    · rcases lt_trichotomy t u with htu | rfl | htu
      · have hc : max l (min u t) = t := by rw [min_eq_right htu.le, max_eq_right htl.le]
        simp only [hD, hc]
        refine (hasDerivAt_bubblePiece l u q t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds htl htu] with s hs using
          bubble_eq_piece q ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      · have hc : max l (min t t) = t := by rw [min_self, max_eq_right htl.le]
        simp only [hD, hc, bubblePieceDeriv_right]
        have hR : HasDerivWithinAt (bubble l t q) 0 (Ici t) t :=
          (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr (fun s hs => bubble_of_ge q hs)
            (bubble_of_ge q le_rfl)
        have hL : HasDerivWithinAt (bubble l t q) 0 (Iic t) t := by
          have hp := (hasDerivAt_bubblePiece l t q t).hasDerivWithinAt (s := Iic t)
          rw [bubblePieceDeriv_right] at hp
          refine hp.congr_of_eventuallyEq ?_ (bubble_eq_piece q ⟨htl.le, le_rfl⟩)
          filter_upwards [inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds htl), self_mem_nhdsWithin]
            with s hs hs' using bubble_eq_piece q ⟨le_of_lt hs.2, hs'⟩
        simpa [Iic_union_Ici] using hL.union hR
      · have hc : max l (min u t) = u := by rw [min_eq_left htu.le, max_eq_right hlu.le]
        simp only [hD, hc, bubblePieceDeriv_right]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds htu] with s hs using bubble_of_ge q (le_of_lt hs)
  have hcont : Continuous D := by
    have hq : Continuous fun t => q.eval t := Polynomial.continuous q
    have hq' : Continuous fun t => (Polynomial.derivative q).eval t :=
      Polynomial.continuous (Polynomial.derivative q)
    simp only [hD, bubblePieceDeriv]
    fun_prop
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
  simpa only [funext fun t => (hderiv t).deriv] using hcont

/-- Control: the unsquared bubble `t(1-t)` on `[0,1]` extended by zero is not `C¹`. -/
theorem unsquared_bubble_not_contDiff :
    ¬ ContDiff ℝ 1 (fun t : ℝ => if t ∈ Icc (0 : ℝ) 1 then t * (1 - t) else 0) := by
  intro h
  set f : ℝ → ℝ := fun t => if t ∈ Icc (0 : ℝ) 1 then t * (1 - t) else 0 with hf
  have hd : HasDerivAt f (deriv f 0) 0 :=
    ((h.differentiable one_ne_zero) 0).hasDerivAt
  have hL : HasDerivWithinAt f 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun s hs => ?_) (by simp [hf])
    simp only [hf]
    split_ifs with hs'
    · rw [le_antisymm hs hs'.1]; ring
    · rfl
  have hR : HasDerivWithinAt f 1 (Ici 0) 0 := by
    have hp : HasDerivAt (fun t : ℝ => t * (1 - t)) 1 0 :=
      ((hasDerivAt_id' (0 : ℝ)).fun_mul ((hasDerivAt_id' (0 : ℝ)).const_sub 1)).congr_deriv
        (by norm_num)
    refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hf])
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (zero_lt_one' ℝ)),
      self_mem_nhdsWithin] with s hs hs'
    simp only [hf, if_pos (show s ∈ Icc (0 : ℝ) 1 from ⟨hs', le_of_lt hs.2⟩)]
  have e0 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hL hd.hasDerivWithinAt
  have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hR hd.hasDerivWithinAt
  rw [← e0] at e1
  exact one_ne_zero e1

/-- A polynomial whose square has zero integral against `(t-l)²(u-t)²` on `[l,u]` is zero. -/
theorem eq_zero_of_bubble_sq {l u : ℝ} (hlu : l < u) (q : ℝ[X])
    (h : ∫ t in l..u, (t - l) ^ 2 * (u - t) ^ 2 * q.eval t ^ 2 = 0) : q = 0 := by
  by_contra hq
  have hc : ∃ c ∈ Ioo l u, q.eval c ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hq (eq_zero_of_infinite_isRoot q ((Ioo_infinite hlu).mono fun x hx => hall x hx))
  obtain ⟨c, hc, hqc⟩ := hc
  have hpos : 0 < ∫ t in l..u, (t - l) ^ 2 * (u - t) ^ 2 * q.eval t ^ 2 := by
    apply intervalIntegral.integral_pos hlu
    · have hq : Continuous fun t => q.eval t := Polynomial.continuous q
      exact (by fun_prop : Continuous fun t => (t - l) ^ 2 * (u - t) ^ 2 * q.eval t ^ 2)
        |>.continuousOn
    · intro x _
      positivity
    · refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
      have h1 : 0 < (c - l) ^ 2 := by have := hc.1; positivity
      have h2 : 0 < (u - c) ^ 2 := by have := hc.2; nlinarith
      exact mul_pos (mul_pos h1 h2) (sq_pos_of_ne_zero hqc)
  exact absurd h (ne_of_gt hpos)

/-- `∫₀¹ tⁿ t²(1-t)² dt`. -/
def bubbleMoment (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ n * (t ^ 2 * (1 - t) ^ 2)

/-- The Hankel form of `bubbleMoment` is injective, for every size. -/
theorem bubbleMoment_injective (n : ℕ) (y : ℕ → ℝ)
    (h : ∀ i < n, ∑ a ∈ range n, y a * bubbleMoment (a + i) = 0) : ∀ a < n, y a = 0 := by
  set q : ℝ[X] := ∑ a ∈ range n, C (y a) * X ^ a with hq
  have heval : ∀ t, q.eval t = ∑ a ∈ range n, y a * t ^ a := by
    intro t; simp [hq, eval_finsetSum]
  have hint : ∀ a i, IntervalIntegrable (fun t : ℝ => y i * (y a * (t ^ (a + i) *
      (t ^ 2 * (1 - t) ^ 2)))) volume 0 1 := fun a i =>
    (by fun_prop : Continuous fun t : ℝ => y i * (y a * (t ^ (a + i) * (t ^ 2 * (1 - t) ^ 2))))
      |>.intervalIntegrable _ _
  have hsq : (∫ t in (0 : ℝ)..1, (t - 0) ^ 2 * (1 - t) ^ 2 * q.eval t ^ 2) = 0 := by
    have hexp : ∀ t : ℝ, (t - 0) ^ 2 * (1 - t) ^ 2 * q.eval t ^ 2 =
        ∑ i ∈ range n, ∑ a ∈ range n, y i * (y a * (t ^ (a + i) * (t ^ 2 * (1 - t) ^ 2))) := by
      intro t
      rw [heval, sq (∑ a ∈ range n, y a * t ^ a), Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun a _ => by fun_prop).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [intervalIntegral.integral_finsetSum fun a _ => hint a i]
    have hterm : ∀ a ∈ range n, (∫ t in (0 : ℝ)..1,
        y i * (y a * (t ^ (a + i) * (t ^ 2 * (1 - t) ^ 2)))) = y i * (y a * bubbleMoment (a + i)) :=
      fun a _ => by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, h i (mem_range.mp hi), mul_zero]
  have hq0 := eq_zero_of_bubble_sq zero_lt_one q hsq
  intro a ha
  have hc := congrArg (fun p : ℝ[X] => p.coeff a) hq0
  simp only [hq, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one,
    mul_zero] at hc
  rwa [Finset.sum_ite_eq, if_pos (mem_range.mpr ha)] at hc

/-- The tensor Hankel form of `bubbleMoment` is injective, for every size. -/
theorem bubbleMoment_injective₂ (n : ℕ) (D : ℕ → ℕ → ℝ)
    (h : ∀ i < n, ∀ j < n, ∑ a ∈ range n, ∑ b ∈ range n,
      D a b * (bubbleMoment (a + i) * bubbleMoment (b + j)) = 0) :
    ∀ a < n, ∀ b < n, D a b = 0 := by
  have hrow : ∀ j < n, ∀ a < n, ∑ b ∈ range n, D a b * bubbleMoment (b + j) = 0 := by
    intro j hj
    refine bubbleMoment_injective n (fun a => ∑ b ∈ range n, D a b * bubbleMoment (b + j))
      fun i hi => ?_
    rw [← h i hi j hj]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  intro a ha
  exact bubbleMoment_injective n (D a) fun j hj => hrow j hj a ha

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
