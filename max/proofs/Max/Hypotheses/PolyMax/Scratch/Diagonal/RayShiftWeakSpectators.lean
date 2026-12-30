import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakBalance

/-! # Residual field bounds before dividing by a pair distance

A far spectator is cheap by its charge, and a near one by its
inverse-cube mass. These two bounds have exactly the same crossover.
The distinguished site retains only the net strength of the pair.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakSpectators

open Electrostatics Challenge.Record RayShiftWeakBalance Finset
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {i j : Fin n} {δ : ℝ}

def load (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : Fin n) :=
  |q k| / dist x (p k)^3

theorem total (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :
    load p q x i ≤ slope p q x :=
  single_le_sum (f := load p q x) (fun _ _ => by unfold load; positivity) (mem_univ i)

theorem rest_load (hp : 0 < δ) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) (k : Fin n) :
    load p (rest q i j) x k ≤ δ * load p q x i := by
  by_cases a : k = i
  · subst k
    rw [load,load,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tiny i).le (by positivity)
  by_cases b : k = j
  · rw [load,rest,if_neg a,if_pos b,abs_zero,zero_div,load]
    positivity
  have h := pair.left.small k a b
  have nn : 0 ≤ mass p q x k := by unfold mass; positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [load,rest,if_neg a,if_neg b,load,dist_eq_norm,dist_eq_norm]
  exact (le_mul_of_one_le_left nn hn).trans h.le

theorem rest_slope (hp : 0 < δ) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) :
    slope p (rest q i j) x ≤ n * (δ * load p q x i) := by
  have h := sum_le_sum (s := univ) (fun k _ => rest_load hp pair tiny k)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Conditioned.slope,load] using h

theorem rest_term (hp : 0 < δ) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) (off : ∀ k, x ≠ p k) (k : Fin n) :
    load p (rest q i j) x k * dist x (p k) ≤ δ * load p q x i * dist x (p i) := by
  rcases le_total (dist x (p k)) (dist x (p i)) with h|h
  · exact mul_le_mul (rest_load hp pair tiny k) h dist_nonneg (by unfold load; positivity)
  have rp := dist_pos.mpr (off i)
  have kp := dist_pos.mpr (off k)
  rw [load,load]
  calc
    _ = |rest q i j k| / dist x (p k)^2 := by field_simp
    _ ≤ δ * |q i| / dist x (p i)^2 :=
        (div_le_div_of_nonneg_right (tiny k).le (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ rp.le h _))
    _ = _ := by field_simp

theorem rest_force (hp : 0 < δ) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) (off : ∀ k, x ≠ p k) :
    ‖field p (rest q i j) x‖ ≤ n * (δ * load p q x i * dist x (p i)) := by
  rw [field]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun k _ => ?_)).trans
    (le_of_eq (show (∑ _k : Fin n, δ * load p q x i * dist x (p i)) = _ from by simp)))
  rw [norm_smul,Real.norm_eq_abs,weight,abs_div,abs_of_nonneg (by positivity :
    0 ≤ dist x (p k)^3),← dist_eq_norm]
  exact rest_term hp pair tiny off k

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakSpectators
