import Max.Hypotheses.PolyMax.Energy.Weighted.Basic
import Max.Hypotheses.PolyMax.Energy.Weighted.Product

/-! # Weighted flux on a truncation away from the sites -/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian Index

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M b : ℝ} {f g φ χ : Space → ℝ}

private theorem smooth_mul (w : Weight p φ b) (h : ContDiff ℝ 2 χ)
    (off : ∀ x ∈ tsupport χ, ∀ i, x ≠ p i) : ContDiff ℝ 2 (φ * χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact (w.smooth x (off _ hx)).mul h.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [show χ y = 0 from hy]

theorem Law.integrable_truncation (h : Law p m M f g) (w : Weight p φ b)
    (smooth : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (off : ∀ x ∈ tsupport χ, ∀ i, x ≠ p i) :
    Integrable (fun x => f x * (Δ φ) x * χ x) := by
  have int := Ratio.integrable_test_mul (f := fun x => f x * (Δ φ) x)
    compact smooth.continuous fun x hx =>
      (h.continuous x (off x hx)).mul (g := Δ φ)
        (Ratio.laplacian_continuousAt (w.smooth x (off x hx)))
  simpa only [mul_comm] using int

theorem Law.truncate (h : Law p m M f g) (w : Weight p φ b) (smooth : ContDiff ℝ 2 χ)
    (compact : HasCompactSupport χ) (pos : ∀ x, 0 ≤ χ x)
    (off : ∀ x ∈ tsupport χ, ∀ i, x ≠ p i)
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    (cross : ∀ i, Integrable (fun x => f x * directional φ (e i) x * directional χ (e i) x)) :
    (∫ x, f x * (Δ φ) x * χ x) = (∫ x, g x * φ x * χ x) -
      (∫ x, f x * φ x * (Δ χ) x) -
      2 * ∑ i, ∫ x, f x * directional φ (e i) x * directional χ (e i) x := by
  have it := h.integrable_truncation w smooth compact off
  have ib : Integrable (fun x => f x * φ x * (Δ χ) x) :=
    Ratio.integrable_mul_laplacian (f := fun x => f x * φ x) smooth compact
      (fun x hx => (h.continuous x (off x hx)).mul w.continuous.continuousAt)
  have eq : (∫ x, g x * φ x * χ x) =
      (∫ x, f x * (Δ φ) x * χ x) + (∫ x, f x * φ x * (Δ χ) x) +
      2 * ∑ i, ∫ x, f x * directional φ (e i) x * directional χ (e i) x := by
    have a := h.test (φ * χ) (smooth_mul w smooth off) compact.mul_left
      (fun x => mul_nonneg (w.nonneg x) (pos x))
      (fun x hx => off x (tsupport_mul_subset_right hx))
    simp only [Pi.mul_apply, ← mul_assoc] at a
    have sum : Integrable (fun x => f x * (Δ φ) x * χ x + f x * φ x * (Δ χ) x) := it.add ib
    have term (x : Space) (hx : ∀ i, x ≠ p i) :
        f x * (Δ (φ * χ)) x =
        f x * (Δ φ) x * χ x + f x * φ x * (Δ χ) x +
        2 * ∑ i, f x * directional φ (e i) x * directional χ (e i) x := by
      rw [laplacian_mul (w.smooth x hx) smooth.contDiffAt e, mul_add, mul_add,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      apply Finset.sum_congr rfl
      intro i _
      ring
    have rest : Integrable (fun x => 2 * ∑ i, f x * directional φ (e i) x *
        directional χ (e i) x) := (integrable_finsetSum Finset.univ (fun i _ => cross i)).const_mul 2
    have away : ∀ᵐ x : Space, ∀ i, x ≠ p i := ae_all_iff.mpr fun i => volume.ae_ne (p i)
    have expand := integral_congr_ae (μ := volume) (away.mono term)
    rw [a, expand, integral_add sum rest, integral_add it ib, integral_const_mul,
      integral_finsetSum _ (fun i _ => cross i)]
  rw [eq]
  ring

end
end Max.Hypotheses.PolyMax.Energy.Flux
