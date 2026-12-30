import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentError

/-! # The exterior linear field in moment norm

The outer sources define a centre value and a matrix. In a separated
annulus with inner slope at most β times the exterior slope, the
equilibrium equation bounds this matrix on each rescaled direction
by 3075β times the exterior slope, provided the centre value is small.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSum

open HeightLaurentPoint HeightLaurentCost HeightLaurentSecant HeightLaurentError
open HeightLaurentWeight HeightMomentSecant Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {U T β : ℝ} {c a : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def center (c a : Space) (U : ℝ) (j : Fin 3) :=
  if dist c a ≤ U/1024 then 0 else field (c-a) j

def coeff (c a : Space) (U : ℝ) (j k : Fin 3) :=
  if dist c a ≤ U/1024 then 0 else base (c-a) j k

def datum (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) (j : Fin 3) :=
  ∑ l, q l * center c (p l) U j

def linear (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U : ℝ) : Mat :=
  Matrix.of fun j k => ∑ l, q l * coeff c (p l) U j k

def remainder (c a : Space) (U T : ℝ) (v : ι → Space) (i : ι) (j : Fin 3) :=
  field (point c T v i-a) j / time T v i -
    (center c a U j / time T v i + ∑ k, coeff c a U j k * dir (v i) k)

theorem single (h : Cone v z U T) (tiny : 32*β ≤ 1)
    (clear : ¬ dist c a ≤ U/1024 → T ≤ β*dist c a) (u : ℝ) (j : Fin 3) :
    Multiplier v z (fun i => u * remainder c a U T v i j)
      (2*innerWeight c a U u + 3072*β*outerWeight c a U u) := by
  by_cases near : dist c a ≤ U/1024
  · simp only [remainder,center,coeff,innerWeight,outerWeight,if_pos near,zero_div,
      zero_mul,sum_const_zero,add_zero,sub_zero,mul_zero]
    exact ((inside_cost h near j).scale u).mono (le_of_eq (by ring))
  simp only [remainder,center,coeff,innerWeight,outerWeight,if_neg near,mul_zero,zero_add]
  exact ((outside_cost h (clear near) tiny j).scale u).mono (le_of_eq (by ring))

omit [Fintype ι] in
theorem identity (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U T : ℝ)
    (v : ι → Space) (i : ι) (j : Fin 3) :
    ∑ l, q l * remainder c (p l) U T v i j =
      Electrostatics.field p q (point c T v i) j / time T v i -
        (datum p q c U j / time T v i + ∑ k, linear p q c U j k * dir (v i) k) := by
  simp only [remainder,datum,linear,Matrix.of_apply,Electrostatics.field,
    Electrostatics.weight,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    mul_sub,mul_add,mul_sum,sum_sub_distrib,sum_add_distrib,sum_div,sum_mul]
  rw [sum_comm (f := fun k l => q l * coeff c (p l) U j k * dir (v i) k)]
  simp only [field,dist_eq_norm,div_eq_mul_inv,mul_assoc,one_mul]

theorem estimate (h : Cone v z U T) (tiny : 32*β ≤ 1)
    (clear : ∀ l, ¬ dist c (p l) ≤ U/1024 → T ≤ β*dist c (p l))
    (weak : interior p q c U ≤ β * exterior p q c U)
    (small : ∀ j, |datum p q c U j| ≤ β * U * exterior p q c U)
    (roots : ∀ i, Electrostatics.Equilibrium p q (point c T v i)) (j : Fin 3) :
    Multiplier v z (fun i => ∑ k, linear p q c U j k * dir (v i) k)
      (3075*β*exterior p q c U) := by
  have db := collect fun l => single h tiny (clear l) (q l) j
  rw [sum_add_distrib,← mul_sum,← mul_sum] at db
  have cb := (extra v z).scale (datum p q c U j / U)
  refine ((db.add cb).neg.mono ?_).congr ?_
  · have up := h.lower
    have bound : |datum p q c U j / U| ≤ β * exterior p q c U := by
      rw [abs_div,abs_of_pos up,div_le_iff₀ up,mul_right_comm]
      exact small j
    change 2*interior p q c U + 3072*β*exterior p q c U + _ ≤ _
    linarith only [weak,bound]
  intro i
  have t := h.at_time i
  have up := h.lower
  rw [identity,(roots i).2,PiLp.zero_apply,zero_div,
    (eq_div_iff t.ne').mpr (h.ratio i)]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSum
