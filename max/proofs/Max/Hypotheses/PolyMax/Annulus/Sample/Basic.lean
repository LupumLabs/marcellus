import Max.Hypotheses.PolyMax.Annulus.Cuts

/-! # Discrepancy for complex squared distances -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n m : ℕ} {u : Fin m → Fin n} {p : Fin n → Space} {δ : ℝ}

/-- Uniform mean, with value zero for the empty sample. -/
def average (v : Fin m → ℝ) := (m:ℝ)⁻¹ * ∑ i, v i

theorem average_const (hn : 0 < n) (x : ℝ) : average (fun _ : Fin n => x) = x := by
  simp only [average,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem average_add (f g : Fin n → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  simp only [average,sum_add_distrib,mul_add]

theorem average_scale (c : ℝ) (f : Fin n → ℝ) :
    average (fun i => c * f i) = c * average f := by
  simp only [average,← mul_sum,mul_left_comm c]

theorem average_bounds {l b : ℝ} {v : Fin m → ℝ} (hm : 0 < m)
    (lo : ∀ i, l ≤ v i) (hi : ∀ i, v i ≤ b) : l ≤ average v ∧ average v ≤ b := by
  have mono {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) : average f ≤ average g :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)
  exact ⟨(average_const hm l).ge.trans (mono lo),(mono hi).trans_eq (average_const hm b)⟩

/-- Fractional masses on the strict upper side of a cut. -/
def above (v : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ := if t < v i then 1 else 0

/-- Every strict upper cut of the complex squared distance has frequency
in the sample within δ of its frequency in the full array. -/
def Tracks (p : Fin n → Space) (u : Fin m → Fin n) (δ : ℝ) : Prop :=
  ∀ (x : Fin 3 → ℂ) (t : ℝ), let f := above (fun i => ‖quad x (p i)‖) t
    |average f - average (f ∘ u)| ≤ δ

end
end Max.Hypotheses.PolyMax.Annulus.Sample
