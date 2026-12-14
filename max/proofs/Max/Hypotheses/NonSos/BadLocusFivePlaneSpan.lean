import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Max.Hypotheses.Sonc.IntegerAmgmBenchmarks

/-!
# Five-Plane Quadratic Bad-Locus Spanning Lemma

Mechanizes the 7-variable degree-20 strictly positive polynomial `h3cPolyJ`
with unattained infimum `0` along five bad planes `{(1, a_i, 1/T, T)}`, and
proves that any linear form or quadratic SOS form vanishing across all five
full planes `{(1, a_i, r, v)}` must be identically zero.
-/

namespace Max.Hypotheses.NonSos.BadLocusFivePlaneSpan

set_option autoImplicit false

open scoped BigOperators
open Max.Hypotheses.Sonc.IntegerAmgmBenchmarks

/-- Five affine-general points `a_i = (i, i^2, i^3, 2 * i^4)` in `ℝ⁴` (`i = 0..4`). -/
def h3cPoint (i : Fin 5) : Fin 4 → ℝ :=
  ![(i : ℝ), (i : ℝ) ^ 2, (i : ℝ) ^ 3, 2 * (i : ℝ) ^ 4]

/-- The 7-variable degree-20 strictly positive polynomial `J(s, z, r, v)`. -/
def h3cPolyJ (s : ℝ) (z : Fin 4 → ℝ) (r v : ℝ) : ℝ :=
  (∏ i : Fin 5, choi4 (fun k => z k - s * h3cPoint i k)) + r ^ 2 + (r * v - 1) ^ 2

/-- H3c (Strict positivity): `J(s, z, r, v) > 0` everywhere on `ℝ⁷`. -/
theorem h3cPolyJ_pos (s : ℝ) (z : Fin 4 → ℝ) (r v : ℝ) :
    0 < h3cPolyJ s z r v := by
  have hprod : 0 ≤ ∏ i : Fin 5, choi4 (fun k => z k - s * h3cPoint i k) :=
    Finset.prod_nonneg fun i _ => choi4_nonneg _
  have hrv : 0 < r ^ 2 + (r * v - 1) ^ 2 := by
    by_cases hr : r = 0
    · subst hr; norm_num
    · have : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      nlinarith [sq_nonneg (r * v - 1)]
  unfold h3cPolyJ
  linarith

/-- H3c (Unattained zero infimum): `J(0, 0, 1/T, T) = 1/T^2` gets arbitrarily close to `0`. -/
theorem h3cPolyJ_inf_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ s z r v, h3cPolyJ s z r v < ε := by
  let T : ℝ := max 1 (1 / ε) + 1
  have hT : 0 < T := by positivity
  have hT_ge : 1 / ε < T := by
    have : 1 / ε ≤ max 1 (1 / ε) := le_max_right _ _
    linarith
  have hT1 : 1 < T := by
    have : (1 : ℝ) ≤ max 1 (1 / ε) := le_max_left _ _
    linarith
  refine ⟨0, 0, 1 / T, T, ?_⟩
  have hprod0 : (∏ i : Fin 5, choi4 (fun k => (0 : Fin 4 → ℝ) k - 0 * h3cPoint i k)) = 0 := by
    have h0 : choi4 (fun k => (0 : Fin 4 → ℝ) k - 0 * h3cPoint 0 k) = 0 := by
      simp [choi4]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5)) h0
  unfold h3cPolyJ
  rw [hprod0, zero_add]
  have hmul : (1 / T) * T = 1 := one_div_mul_cancel (ne_of_gt hT)
  rw [hmul, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  have hinv : 1 / T < ε := by
    rw [div_lt_iff₀ hT]
    have := (div_lt_iff₀ hε).mp hT_ge
    linarith
  calc (1 / T) ^ 2 = (1 / T) * (1 / T) := sq _
    _ < 1 * (1 / T) := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      rw [div_lt_one hT]
      exact hT1
    _ = 1 / T := one_mul _
    _ < ε := hinv

/-- H3c (Bad-plane limit witness): on EVERY one of the five bad planes
`{(1, a_i, 1 / T, T) | T > 0}` (`i = 0..4`), the degree-20 Choi product vanishes
identically and `J(1, a_i, 1 / T, T) = 1 / T^2 → 0^+`. -/
theorem h3cPolyJ_on_bad_plane (i : Fin 5) {T : ℝ} (hT : T ≠ 0) :
    h3cPolyJ 1 (h3cPoint i) (1 / T) T = (1 / T) ^ 2 := by
  have hzero : choi4 (fun k => h3cPoint i k - 1 * h3cPoint i k) = 0 := by
    simp [choi4]
  have hprod0 : (∏ j : Fin 5, choi4 (fun k => h3cPoint i k - 1 * h3cPoint j k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  unfold h3cPolyJ
  rw [hprod0, zero_add, one_div_mul_cancel hT, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]

/-- H3c (Linear spanning obstruction on the five bad planes): ANY linear form
`L(s, z, r, v) = α * s + ∑ β_k z_k + γ * r + δ * v` vanishing on all five bad planes
`{(1, a_i, r, v) | r, v ∈ ℝ}` (`i = 0..4`) must be identically zero. -/
theorem h3c_linear_vanishing_on_five_planes_eq_zero
    (α γ δ : ℝ) (β : Fin 4 → ℝ)
    (hvan : ∀ (i : Fin 5) (r v : ℝ),
      α * 1 + (∑ k : Fin 4, β k * h3cPoint i k) + γ * r + δ * v = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have hγ : γ = 0 := by
    have h0 := hvan 0 0 0
    have h1 := hvan 0 1 0
    linarith
  have hδ : δ = 0 := by
    have h0 := hvan 0 0 0
    have h1 := hvan 0 0 1
    linarith
  have h0 := hvan 0 0 0
  have h1 := hvan 1 0 0
  have h2 := hvan 2 0 0
  have h3 := hvan 3 0 0
  have h4 := hvan 4 0 0
  simp only [Fin.sum_univ_four, h3cPoint, hγ, hδ, zero_mul, add_zero, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have hα : α = 0 := by linarith
  have hb0 : β 0 = 0 := by linarith
  have hb1 : β 1 = 0 := by linarith
  have hb2 : β 2 = 0 := by linarith
  have hb3 : β 3 = 0 := by linarith
  refine ⟨hα, ?_, hγ, hδ⟩
  ext k
  fin_cases k <;> assumption

private lemma list_sum_sq_eq_zero {xs : List ℝ} (hsum : (xs.map (fun x => x ^ 2)).sum = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro _ h; simp at h
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hrest : 0 ≤ (xs.map (fun x => x ^ 2)).sum := by
      clear hsum ih a
      induction xs with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (sq_nonneg b) ihb
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, hrest]
    have hxs : (xs.map (fun x => x ^ 2)).sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sq_eq_zero_iff.mp ha
    · exact ih hxs x hx

/-- H3c (Conditional quadratic SOS spanning lemma): ANY quadratic SOS form
`Q(s, z, r, v) = ∑_m (L_m(s, z, r, v))^2` that vanishes across all five planes
`{(1, a_i, r, v) | r, v ∈ ℝ}` (`i = 0..4`) must have every constituent linear form
identically zero (so `Q ≡ 0`). -/
theorem h3c_quad_sos_vanishing_on_five_planes_eq_zero
    (forms : List (ℝ × (Fin 4 → ℝ) × ℝ × ℝ))
    (hvan : ∀ (i : Fin 5) (r v : ℝ),
      (forms.map (fun L =>
        (L.1 * 1 + (∑ k : Fin 4, L.2.1 k * h3cPoint i k) + L.2.2.1 * r + L.2.2.2 * v) ^ 2)).sum = 0) :
    ∀ L ∈ forms, L.1 = 0 ∧ L.2.1 = 0 ∧ L.2.2.1 = 0 ∧ L.2.2.2 = 0 := by
  intro L hL
  refine h3c_linear_vanishing_on_five_planes_eq_zero L.1 L.2.2.1 L.2.2.2 L.2.1 fun i r v => ?_
  have hsum := hvan i r v
  have hmap :
      (forms.map (fun M =>
        (M.1 * 1 + (∑ k : Fin 4, M.2.1 k * h3cPoint i k) + M.2.2.1 * r + M.2.2.2 * v) ^ 2)) =
      ((forms.map (fun M =>
        M.1 * 1 + (∑ k : Fin 4, M.2.1 k * h3cPoint i k) + M.2.2.1 * r + M.2.2.2 * v)).map
        (fun x => x ^ 2)) := by
    simp [List.map_map]
  rw [hmap] at hsum
  exact list_sum_sq_eq_zero hsum _ (List.mem_map_of_mem hL)

end Max.Hypotheses.NonSos.BadLocusFivePlaneSpan
