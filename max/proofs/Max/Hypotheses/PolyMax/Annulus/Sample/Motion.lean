import Max.Hypotheses.PolyMax.Annulus.Sample.Basic
import Max.Hypotheses.PolyMax.Splitting.Motion

/-! # One displacement changes the sampled cut frequencies by at most one atom -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n m : ℕ} {u : Fin m → Fin n} {p : Fin n → Space} {δ : ℝ}

private theorem change {v w : Fin n → ℝ} (j : Fin n)
    (same : ∀ i, i ≠ j → v i = w i) (t : ℝ) :
    |average (above v t) - average (above w t)| ≤ (n:ℝ)⁻¹ := by
  rw [average,average,← mul_sub,← sum_sub_distrib,sum_eq_single j,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  · refine mul_le_of_le_one_right (by positivity) ?_
    unfold above
    split <;> split <;> norm_num
  · intro i _ ne
    simp [above,same i ne]
  · simp

/-- The displaced site may be chosen inside the sample. -/
theorem Tracks.move (h : Tracks p u δ) (inj : Function.Injective u) (j : Fin m) (d : Space) :
    Tracks (OneSite.move p (u j) d) u (δ + (n:ℝ)⁻¹ + (m:ℝ)⁻¹) := by
  intro x t
  let v := fun i => ‖quad x (p i)‖
  let w := fun i => ‖quad x (OneSite.move p (u j) d i)‖
  have eq (i) (ne : i ≠ u j) : w i = v i := by simp [v,w,OneSite.move_other p d ne]
  have first := change (u j) eq t
  have last := change (v := w ∘ u) (w := v ∘ u) j
    (fun i ne => eq (u i) (inj.ne ne)) t
  have mid : |average (above v t) - average (above (v ∘ u) t)| ≤ δ := h x t
  change |average (above w t) - average (above (w ∘ u) t)| ≤ _
  rw [abs_sub_le_iff] at first mid last ⊢
  constructor <;> linarith

/-- Discrepancies add when taking a smaller sample of the sample. -/
theorem Tracks.comp {l : ℕ} {v : Fin l → Fin m} {ε : ℝ}
    (h : Tracks p u δ) (g : Tracks (p ∘ u) v ε) : Tracks p (u ∘ v) (δ + ε) := by
  intro x t
  let f := above (fun i => ‖quad x (p i)‖) t
  exact (abs_sub_le (average f) (average (f ∘ u)) (average ((f ∘ u) ∘ v))).trans
    (add_le_add (h x t) (g x t))

theorem Tracks.mono {ε : ℝ} (h : Tracks p u δ) (le : δ ≤ ε) : Tracks p u ε :=
  fun x t => (h x t).trans le

end
end Max.Hypotheses.PolyMax.Annulus.Sample
