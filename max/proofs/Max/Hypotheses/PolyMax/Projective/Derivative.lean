import Max.Hypotheses.PolyMax.Projective.Weights

/-! # Cross terms in the differential of the ordered equations -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c w : Fin n → ℝ} {r : Fin b → ℝ} {y : Fin b → ℂ}

private theorem sum_rate (u z v : ℂ) (e : ℝ) :
    ∑ j, (w j : ℂ) * rate (d j) e z v / form (d j) u =
      e / 2 * (cross d w u z * v + cross d w u (conj z) * conj v) := by
  simp only [cross,sum_mul,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [rate_complex]
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- Separate motion of the row argument from motion of the common weights. -/
theorem row_deriv (c : Fin n → ℝ) (r : Fin b → ℝ) (hn : NoPole d y)
    (v : Fin b → ℂ) (i : Fin b) :
    let w := weights d c r y
    HasDerivAt (fun t : ℝ => system d c r (y + t • v) i)
      (cross d w (y i) (y i) * v i +
        ∑ h, (r h:ℂ)/2 * (cross d w (y i) (y h) * v h +
          cross d w (y i) (conj (y h)) * conj (v h))) 0 := by
  intro w
  have der := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (weights_deriv c r hn v j).ofReal_comp.div (form_deriv (d j) (y i) (v i))
      (by simpa using hn i j)
  simp only [zero_smul,add_zero,Complex.ofReal_mul,Complex.ofReal_sum] at der
  convert! der using 1
  simp_rw [← sum_rate]
  rw [Finset.sum_comm,cross,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [w]
  rw [← sum_div,← mul_sum]
  field_simp [hn i j]
  ring

def interaction (r : Fin b → ℝ) (y v : Fin b → ℂ) (i : Fin b) :=
  ∑ h, (r h:ℂ)/2 *
    ((if y i = y h then v h else 0) + if y i = conj (y h) then conj (v h) else 0)

def slope (d w : Fin n → ℝ) (y : Fin b → ℂ) (i : Fin b) := cross d w (y i) (y i)

/-- At a solution, distinct conjugacy classes of slots decouple.
Coincident slots stay in the same block. -/
theorem derivative (hn : NoPole d y) (root : system d c r y = 0) (v : Fin b → ℂ) :
    HasDerivAt (fun t : ℝ => system d c r (y + t • v))
      (fun i => slope d (weights d c r y) y i * (v i + interaction r y v i)) 0 := by
  let w := weights d c r y
  have zero (i) : row d w (y i) = 0 := congrFun root i
  have cz (i) : row d w (conj (y i)) = 0 := by rw [← conj_row,zero,map_zero]
  apply hasDerivAt_pi.mpr
  intro i
  convert! row_deriv c r hn v i using 1
  rw [slope,mul_add,interaction,mul_sum]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  have one : cross d w (y i) (y i) * (if y i = y h then v h else 0) =
      cross d w (y i) (y h) * v h := by
    split
    · rename_i eq; rw [eq]
    rename_i ne
    rw [cross_zero (hn i) (hn h) (zero i) (zero h) ne,mul_zero,zero_mul]
  have two : cross d w (y i) (y i) * (if y i = conj (y h) then conj (v h) else 0) =
      cross d w (y i) (conj (y h)) * conj (v h) := by
    split
    · rename_i eq; rw [eq]
    rename_i ne
    rw [cross_zero (hn i) (hn.conj_right h) (zero i) (cz h) ne,mul_zero,zero_mul]
  rw [mul_left_comm,mul_add,one,two]

end
end Max.Hypotheses.PolyMax.Projective
