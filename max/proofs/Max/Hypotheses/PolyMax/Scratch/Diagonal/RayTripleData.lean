import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Two balanced triples with a separate nearest pair

The six far strengths form two centered second differences. The
nearest sites are the remaining antipodal pair and their strengths
are fourth order. Every positive spacing gives distinct sites,
an active nonneutral array and an exact off-site equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleData

open Electrostatics Resolution.SplitScale Finset

set_option autoImplicit false
noncomputable section

def a : Space := !₂[0,0,1]

def v (u : ℝ) : Space := !₂[2,u,0]

def p (δ : ℝ) : Fin 8 → Space :=
  ![a,-a,v (-δ),v 0,v δ,-v (-δ),-v 0,-v δ]

def q (δ : ℝ) : Fin 8 → ℝ := ![δ^4,δ^4,1,-2,1,1,-2,1]

def R (δ : ℝ) := Real.sqrt (4+δ^2)

def r (δ : ℝ) : Fin 8 → ℝ := ![1,1,R δ,2,R δ,R δ,2,R δ]

variable {δ : ℝ}

theorem square (δ : ℝ) : (R δ)^2 = 4+δ^2 := Real.sq_sqrt (by positivity)

theorem positive (δ : ℝ) : 2 ≤ R δ :=
  le_of_sq_le_sq (by rw [square]; nlinarith [sq_nonneg δ]) (Real.sqrt_nonneg _)

theorem unit_a : ‖a‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg a),EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [a,Matrix.cons_val_two]

theorem length (u : ℝ) : ‖v u‖ = R u := by
  rw [← Real.sqrt_sq (norm_nonneg (v u)),EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [v,R,sq_abs,Matrix.cons_val_two]

theorem distance (δ : ℝ) (i : Fin 8) : dist 0 (p δ i) = r δ i := by
  rw [dist_zero_left]
  have z : R 0 = 2 := by have h := positive 0; nlinarith [square 0]
  have e : R (-δ) = R δ := by simp [R]
  fin_cases i <;> simp [p,r,unit_a,length,z,e]

theorem lower (δ : ℝ) (i : Fin 8) : 1 ≤ dist 0 (p δ i) := by
  rw [distance]
  have := positive δ
  fin_cases i <;> simp [r] <;> linarith

theorem off (δ : ℝ) (i : Fin 8) : 0 ≠ p δ i :=
  dist_pos.mp (zero_lt_one.trans_le (lower ..))

theorem clearance (δ : ℝ) : gap (p δ) 0 = 1 :=
  le_antisymm ((nearest _ _ 0).trans_eq (distance δ 0))
    (le_inf' univ_nonempty _ fun i _ => lower δ i)

theorem active (dp : 0 < δ) (i : Fin 8) : q δ i ≠ 0 := by
  fin_cases i <;> norm_num [q,dp.ne']

theorem total (δ : ℝ) : ∑ i, q δ i = 2*δ^4 := by
  simp [q,Fin.sum_univ_succ]
  ring

theorem equilibrium (δ : ℝ) : Equilibrium (p δ) (q δ) 0 := by
  refine ⟨off δ,?_⟩
  simp only [field,weight,distance]
  simp [Fin.sum_univ_succ,p,q,r]
  module

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleData
