import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialInner

/-! # Charging the exterior correction at one distant root

The cube-scaled secant costs O(T³ times the exterior slope).
For its axial correction a single root with radius at least T/4
bounds T² times the field at that row by 256 times the inner mass.
Transporting to any other anchor costs at most 5376 times T³ times
the exterior slope. No distance between roots occurs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialOuter

open Electrostatics Conditioned HeightLaurentCost HeightLaurentPoint HeightLaurentMatrix
open HeightLaurentWeight HeightLaurentChord HeightAdaptiveRadial HeightAdaptiveRadialInner Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q r : Fin n → ℝ}

theorem ordered (h : Cone v z U T) (i : ι) : U ≤ T := by
  have st := (le_abs_self _).trans (value h (time_cost h) i)
  exact (h.ratio i).symm.le.trans
    ((mul_le_of_le_one_left (h.at_time i).le ((le_abs_self _).trans (h.small i))).trans st)

theorem entry (h : Cone v z U T) (out : Far p r c T) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => mat p r c U T v z b i j k) (448 * slope p r c) := by
  have each (l : Fin n) : Multiplier v z
      (fun i => r l * transfer c (p l) U T v z b i j k) (448*(|r l|/dist c (p l)^3)) := by
    by_cases nz : r l = 0
    · simpa [nz] using literal v z 0
    have high := out l nz
    have dist' := (far h high b).1
    have tp := h.upper
    have pos : 0 < dist c (p l) := by linarith
    have away : U/1024 < dist c (p l) := by linarith only [high,ordered h b,tp]
    apply (single h (fun _ => high) b (r l) j k).mono
    rw [innerWeight,if_neg away.not_ge,mul_zero,zero_add]
    have low : dist c (p l) ≤ 2 * dist (point c T v b) (p l) := by
      linarith only [HeightLaurentWeight.range h c b,dist',tp,dist_triangle_left c (p l)
        (point c T v b)]
    have cube := pow_le_pow_left₀ pos.le low 3
    have dp : 0 < dist (point c T v b) (p l) := by linarith
    field_simp
    linarith only [cube]
  rw [Conditioned.slope,mul_sum]
  exact collect each

theorem difference (h : Cone v z U T) (out : Far p r c T)
    (b i : ι) (away : ∀ l, point c T v b ≠ p l) (j : Fin 3) :
    |field p r (point c T v i) j - field p r (point c T v b) j| ≤
      5376 * T * slope p r c := by
  rw [← increment h away r i j]
  have length (k : Fin 3) : |point c T v i k - point c T v b k| ≤ 4*T := by
    rw [← PiLp.sub_apply,← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le _ _).trans
    rw [← dist_eq_norm]
    linarith only [HeightLaurentWeight.range h c b,HeightLaurentWeight.range h c i,
      dist_triangle_right (point c T v i) (point c T v b) c]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (le_of_eq (show ∑ _ : Fin 3, 448*slope p r c*(4*T) = _ by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring))
  apply sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul (value h (entry h out b j k) i) (length k) (abs_nonneg _)
    (entry h out b j k).pos

theorem anchor (h : Cone v z U T) (near : Near p q c U) (out : Far p r c T)
    (i : ι) (upper : T ≤ 4*time T v i) (root : Equilibrium p (q+r) (point c T v i))
    (b : ι) (j : Fin 3) :
    T^2 * |field p r (point c T v b) j| ≤ 256*mass q + 5376*T^3*slope p r c := by
  let f (a : ι) := field p r (point c T v a) j
  have cancel : |f i| = |field p q (point c T v i) j| := by
    have eq := congrArg (fun w : Space => w j) root.2
    rw [HeightAdaptiveRadialInner.add,PiLp.add_apply,PiLp.zero_apply] at eq
    exact (congrArg abs (eq_neg_of_add_eq_zero_right eq)).trans (abs_neg _)
  have atRoot : T^2*|f i| ≤ 256*mass q := by
    rw [cancel]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.upper.le upper 2)
      (abs_nonneg _)).trans (by linarith only [force h near i j])
  have jump : |f b-f i| ≤ 5376*T*slope p r c := difference h out i b root.1 j
  have tri := abs_sub_abs_le_abs_sub (f b) (f i)
  change T^2*|f b| ≤ _
  linarith only [atRoot,mul_le_mul_of_nonneg_left (tri.trans jump) (sq_nonneg T)]

theorem entries (h : Cone v z U T) (near : Near p q c U) (out : Far p r c T)
    (i : ι) (upper : T ≤ 4*time T v i) (root : Equilibrium p (q+r) (point c T v i))
    (b : ι) (j k : Fin 3) :
    Multiplier v z (fun a => adjusted p r c U T v z b a j k)
      (512*mass q + 11200*T^3*slope p r c) := by
  have first := ((time_cost h).pow 3).mul (entry h out b j k)
  have next := (factor_cost h b k).mul (literal v z (field p r (point c T v b) j))
  exact (first.add next).mono (by linarith only [anchor h near out i upper root b j])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialOuter
