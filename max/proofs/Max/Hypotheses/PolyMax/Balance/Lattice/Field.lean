import Max.Hypotheses.PolyMax.Balance.Lattice.Weights

/-! # Field components as the errors in the two amplitudes -/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {m : ℕ} {s : ℝ} {z u : ℝ × ℝ}

theorem sum_coord {ι : Type*} [Fintype ι] (f : ι → Space) (i : Fin 3) :
    (∑ j, f j) i = ∑ j, f j i :=
  map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i) _ _

def total (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) : ℝ := mass m z - 2*a s u z + 2*b s u z

def axial (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) : ℝ := 2*a s u z - 4*b s u z + s*moment m z

theorem total_eq (m : ℕ) (hs : 0 < s) (u z : ℝ × ℝ) :
    ∑ i, weight (sites m s) (charges m s u) (point s z) i = total m s u z := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_four]
  simp only [near_weight _ _ _ _ (Or.inl rfl),near_weight _ _ _ _ (Or.inr rfl),
    far_weight _ _ _ _ (Or.inl rfl),far_weight _ _ _ _ (Or.inr rfl),row_weight hs,total,mass]
  ring

def force (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) := field (sites m s) (charges m s u) (point s z)

theorem components (m : ℕ) (hs : 0 < s) (u z : ℝ × ℝ) :
    force m s u z 0 = 0 ∧
    force m s u z 1 = total m s u z * (s*z.1) - axial m s u z ∧
    force m s u z 2 = total m s u z * (s*z.2) := by
  have coord (k : Fin 3) : force m s u z k = total m s u z * point s z k -
      ∑ i, weight (sites m s) (charges m s u) (point s z) i * sites m s i k := by
    rw [force,field_eq,total_eq m hs,PiLp.sub_apply,sum_coord]
    simp only [PiLp.smul_apply,smul_eq_mul]
  rw [coord 0,coord 1,coord 2]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_four,
    near_weight _ _ _ _ (Or.inl rfl),near_weight _ _ _ _ (Or.inr rfl),
    far_weight _ _ _ _ (Or.inl rfl),far_weight _ _ _ _ (Or.inr rfl),row_weight hs]
  norm_num [sites,background,point,axial,moment,Finset.mul_sum]
  have eq : ∑ j : Fin m, wt z j * (s * j) = ∑ j : Fin m, s * (j * wt z j) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  ring

theorem first_error (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) :
    first m s z = u.1 + near s z^3 * (total m s u z + axial m s u z / 2) := by
  have h : near s z ^ 3 * a s u z = u.1 := mul_div_cancel₀ _ (pow_ne_zero 3 (near_pos s z).ne')
  unfold first total axial
  linear_combination h

theorem second_error (m : ℕ) (s : ℝ) (u z : ℝ × ℝ) :
    second m s z = amplitude s u + far s z^3 * (total m s u z + axial m s u z) := by
  have h : 2 * far s z ^ 3 * b s u z = amplitude s u :=
    mul_div_cancel₀ _ (by have := far_pos s z; positivity)
  unfold second total axial
  linear_combination h

theorem totals_zero (hit : target m s z = u) :
    total m s u z = 0 ∧ axial m s u z = 0 := by
  have e : first m s z = u.1 := congrArg Prod.fst hit
  have f : second m s z = amplitude s u := by rw [← hit, amplitude_target]
  rw [first_error m s u z] at e
  rw [second_error m s u z] at f
  have a := (mul_eq_zero.mp (add_eq_left.mp e)).resolve_left (pow_ne_zero _ (near_pos s z).ne')
  have b := (mul_eq_zero.mp (add_eq_left.mp f)).resolve_left (pow_ne_zero _ (far_pos s z).ne')
  constructor <;> linarith

theorem equilibrium (hs : 0 < s) (hz : z.2 ≠ 0) (hit : target m s z = u) :
    Equilibrium (sites m s) (charges m s u) (point s z) := by
  obtain ⟨p,q⟩ := totals_zero hit
  obtain ⟨x,y,w⟩ := components m hs u z
  rw [p,q,zero_mul,sub_zero] at y
  rw [p,zero_mul] at w
  refine ⟨away m hs hz,?_⟩
  ext k
  fin_cases k
  · exact x
  · exact y
  · exact w

end
end Max.Hypotheses.PolyMax.Balance.Lattice
