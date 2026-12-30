import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Cluster
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Cover
import Max.Hypotheses.PolyMax.Annulus.Dominant

/-! # Positive grouped nonreal mass with one dominant strength -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Metric Sheet Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}

private theorem sign_dominant (h : Dominant p q o M) (u : Signs n) :
    Dominant p (charges q u) o M := by
  have eq (i) : |charges q u i| = |q i| := by
    simp [charges,polarity,apply_ite abs]
  refine ⟨h.large,h.size,h.sep,h.diam,mul_ne_zero (polarity_ne _) h.active,fun i hi => ?_⟩
  rw [eq,eq]
  exact h.weak i hi

/-- There may be exponentially many real lifts. Group the choices of signs
at each weak site before paying for the change in their positions. -/
theorem dominant_mass (hn : 2 ≤ n) (h : Dominant p q o M)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (Real.exp (n / M^7) * 8) := by
  classical
  let S := (univ.erase o).filter fun i => q i ≠ 0
  have hp : Function.Injective p := by
    intro i j eq
    by_contra ne
    have a := h.sep i j ne
    rw [eq,dist_self,mul_zero] at a
    norm_num at a
  have ne (i) (hi : i ∈ S) := (mem_erase.mp (mem_filter.mp hi).1).1
  have rows (i) (hi : i ∈ S) (u : Signs n) :=
    (sign_dominant h u).unique (ne i hi) (mul_ne_zero (polarity_ne _) (mem_filter.mp hi).2)
  choose! x near root only using rows
  have cover (u : Signs n) (z) (hz : Nondegenerate p (charges q u) z) :
      ∃ i ∈ S, x i u = z := by
    have d := sign_dominant h u
    obtain ⟨i,hi,inBall⟩ := d.localize hz.1
    have active : q i ≠ 0 :=
      right_ne_zero_of_mul ((d.of_root hi inBall hz.1).1 : polarity (u i) * q i ≠ 0)
    have mem : i ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,active⟩
    exact ⟨i,mem,(only i mem u z inBall hz.1).symm⟩
  have small (i) (hi : i ∈ S) (u) : dist (x i u) (p i) ≤ 1/M^10 := by
    have d := sign_dominant h u
    obtain ⟨act,eq⟩ := d.of_root (ne i hi) (near i hi u) (root i hi u)
    rw [dist_eq_norm,← eq]
    exact d.step_small (ne i hi) act (near i hi u)
  refine (mass_cover S x cover e (univ.erase k) y).trans ?_
  apply (sum_le_sum (s := S) fun i hi =>
    cluster hn h.pos hp h.sep h.diam i (x i) (small i hi)
      (fun u j hj => (h.separated (near i hi u) j hj).le) e k y).trans
  rw [sum_const,nsmul_eq_mul]
  have size : S.card ≤ n - 1 := (card_filter_le _ _).trans_eq (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

/-- A uniform linear budget, using only the dominance scale. -/
theorem dominant_linear (hn : 2 ≤ n) (h : Dominant p q o M)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    realMass p q e (univ.erase k) y ≤ (n-1 : ℕ) * (9:ℝ) := by
  have hm := h.pos
  have small : n / M^7 ≤ (1/9 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,pow_succ M 6]
    rw [mul_comm]
    exact mul_le_mul ((by norm_num : (9:ℝ) ≤ 4^6).trans (by gcongr; exact h.large))
      h.size (by positivity) (by positivity)
  refine (dominant_mass hn h e k y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr small).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))) (by norm_num : (0:ℝ) ≤ 8)).trans
  norm_num

/-- Uniform in the center and the path. The sign is asserted only for the sum. -/
theorem dominant_positive (gp : General p) (four : 4 ≤ n) (h : Dominant p q o M)
    (hq : ∀ i, q i ≠ 0) (full : Full p (fun i => (q i : ℂ)))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    0 < nonrealMass p q e (univ.erase k) y := by
  have big : (36:ℝ) < 9 * (n-1:ℕ) * (n-2:ℕ) + 16 := by
    have a : (3:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    have b : (2:ℝ) ≤ (n-2:ℕ) := by exact_mod_cast (by omega : 2 ≤ n - 2)
    nlinarith [mul_le_mul a b (by norm_num) (by positivity)]
  have pos : 0 < ((n-1:ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  linarith only [path_split gp four hq full e k y,dominant_linear (by omega) h e k y,
    mul_lt_mul_of_pos_left big pos]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
