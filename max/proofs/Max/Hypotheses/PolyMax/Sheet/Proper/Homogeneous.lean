import Max.Hypotheses.PolyMax.Sheet.Proper.Extension
import Max.Hypotheses.PolyMax.Sheet.Relative.Budget

/-! # The softened system in homogeneous coordinates -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n}

abbrev Domain (j : Fin n) := Blocks Spatial (Ratio j)

/-- Homogeneous numerator of the squared softened distance. -/
def radial (p : Fin n → Space) (t : ℝ) (z : Domain j) (i : Fin n) :=
  z.1.2 none + z.1.1 * (‖p i‖ ^ 2 + t^2) - 2 * ∑ k, z.1.2 (some k) * p i k

/-- Homogeneous coordinate for a signed ratio, including the anchor. -/
def axis (z : Domain j) (i : Fin n) : ℝ :=
  if e : i = j then z.2.1 else z.2.2 ⟨i,e⟩

def homogeneous (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ)
    (z : Domain j) : Spatial ⊕ Ratio j → ℝ :=
  Sum.elim (fun c => c.elim (z.1.1 * z.1.2 none - ∑ k, z.1.2 (some k) ^ 2)
    (fun k => (∑ i, q i * axis z i ^ 3 * (z.1.2 (some k) - z.1.1 * p i k)) -
      t * (radial p t z j - z.1.1 * t^2) * z.2.1^3 *
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) k))
    (fun i => z.2.2 i ^ 2 * radial p t z i.val - z.2.1^2 * radial p t z j)

theorem continuous_homogeneous (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    Continuous (homogeneous p q j t) := by
  have c (i) : Continuous (fun z : Domain j => axis z i) := by
    by_cases e : i = j <;> simp only [axis,e,↓reduceDIte] <;> fun_prop
  refine continuous_pi fun i => ?_
  rcases i with (_ | k) | i <;>
    simp only [homogeneous,Sum.elim_inl,Sum.elim_inr,Option.elim,radial] <;> fun_prop

theorem radial_chart (p : Fin n → Space) (t : ℝ) (z : Point j) (a b : ℝ) (i : Fin n) :
    radial p t (chart z a b) i = a * D p j t z i := by
  simp only [chart,radial,D,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

theorem axis_chart (z : Point j) (a b : ℝ) (i : Fin n) :
    axis (chart z a b) i = b * v j z i := by
  by_cases h : i = j <;> simp [axis,v,chart,h]

theorem homogeneous_chart (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (t : ℝ) (z : Point j) (a b : ℝ) (i : Spatial ⊕ Ratio j) :
    homogeneous p q j t (chart z a b) i =
      a ^ (degrees j i).1 * b ^ (degrees j i).2 * system p q j t z i := by
  rcases i with (_ | k) | i
  · simp only [homogeneous,Sum.elim_inl,Option.elim,system_norm,degrees,chart,Pi.smul_apply,
      smul_eq_mul,Fin.sum_univ_three]
    ring
  · simp only [homogeneous,Sum.elim_inl,Option.elim,system_force,degrees,axis_chart,radial_chart,
      pow_one,mul_sub (a * b^3),mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [chart,Pi.smul_apply,smul_eq_mul]
      ring
    · simp only [chart]
      ring
  · simp only [homogeneous,Sum.elim_inr,system_ratio,degrees,radial_chart]
    simp only [chart,Pi.smul_apply,smul_eq_mul]
    ring

end
end Max.Hypotheses.PolyMax.Sheet.Proper
