import Max.Hypotheses.PolyMax.Annulus.Distance
import Max.Hypotheses.PolyMax.Annulus.Restriction
import Max.Hypotheses.PolyMax.Annulus.Equations

/-! # A common analytic distance scale on retained label sets -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology

set_option autoImplicit false
noncomputable section

open Lift

variable {m n : ℕ} {p : Fin n → Space} {o : Fin n} {M : ℝ}
  {a : Fin n → ℂ} {z : Point n}

structure Scale (p : Fin n → Space) (o : Fin n) (M : ℝ) : Prop where
  large : 8 ≤ M
  size : (n : ℝ) ≤ M
  sites : ∀ i, ‖p i‖ ≤ M
  mark : Distance.Marked p M o

theorem Scale.pos (h : Scale p o M) : 0 < M := by linarith [h.large]

theorem Scale.restrict (e : Fin m ↪ Fin n) (i : Fin m)
    (h : Scale p (e i) M) : Scale (p ∘ e) i M := by
  have size : m ≤ n := by simpa using Fintype.card_le_of_injective _ e.injective
  exact ⟨h.large,(Nat.cast_le.mpr size).trans h.size,fun j => h.sites (e j),
    h.mark.restrict e.injective⟩

/-- Signed distance relative to the anchor, in inverse-distance coordinates. -/
def ratio (o i : Fin n) (z : Point n) := z (.inr o) / z (.inr i)

theorem analytic_ratio (root : system p a z = 0) (o i : Fin n) :
    AnalyticAt ℂ (ratio o i) z :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inr o)).analyticAt z).div
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord n => ℂ) (.inr i)).analyticAt z)
    (active root i)

theorem ratio_eq (o i : Fin n) (z : Point n) :
    ratio o i z = radii z i / radii z o := by
  simp [ratio,radii,div_eq_mul_inv,mul_comm]

theorem Scale.bound (h : Scale p o M) (root : system p a z = 0)
    (base : 1/2 ≤ ‖a o‖) (spread : ∀ j, ‖a j‖ ≤ 2) (i : Fin n) :
    ‖ratio o i z‖ ≤ M^100 := by
  have hm := h.pos
  have aj := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) base
  have sp (j) : ‖a j‖ ≤ M * ‖a o‖ := (spread j).trans (by
    nlinarith [mul_le_mul h.large base (by norm_num) hm.le])
  have le := distance_bound_marked (by linarith [h.large]) h.size h.sites o h.mark
    (norm_pos_iff.mp aj) sp (squares root) (nonzero root) (force root) i
  rw [ratio_eq,norm_div,div_le_iff₀ (norm_pos_iff.mpr (nonzero root o))]
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg hm.le _) (norm_nonneg _))
  rw [mul_pow,← pow_mul]
  exact le

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
