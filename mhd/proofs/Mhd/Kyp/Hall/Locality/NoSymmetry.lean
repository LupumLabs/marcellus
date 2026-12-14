import Mhd.Kyp.Hall.Locality.SharpRate

/-!
# Dropping live symmetry destroys the lower rate bound

Feed the inverse differences into just the two unpenalized rows. A copy
of the third input cancels the mixed term at a cost of one squared
difference. This construction makes no claim about the storage window.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle Real

variable {m : ℕ} [NeZero (2*m)] {Z : Field m →ₗ[ℝ] Field m} {r : ℝ}

private def rows (Z : Field m →ₗ[ℝ] Field m) : State m →ₗ[ℝ] State m where
  toFun x := fun (k,i) =>
    ![C (Z (channel x 1)) i + x (2,i), C (Z (channel x 0)) i, 0, 0] k
  map_add' x y := by
    have ha (k : Fin 4) : channel (x+y) k = channel x k + channel y k := rfl
    funext ⟨k,i⟩
    fin_cases k <;> simp [ha,C,Matrix.cons_val] <;> ring
  map_smul' a x := by
    have ha (k : Fin 4) : channel (a • x) k = a • channel x k := rfl
    funext ⟨k,i⟩
    fin_cases k <;> simp [ha,C,Matrix.cons_val] <;> ring

private theorem pairing (g : Green Z r) {x : State m} (hx : Live x) :
    rows Z x ⬝ᵥ G 0 x = energy x 0 + energy x 1 - C (channel x 2) ⬝ᵥ C (channel x 2) := by
  have cancel := g.cancel_channel hx
  rw [dot_channels,G_zero]
  change (C (Z (channel x 1)) + channel x 2) ⬝ᵥ (C (channel x 1) + C (C (channel x 2))) +
    C (Z (channel x 0)) ⬝ᵥ C (channel x 0) + (0 : Field m) ⬝ᵥ _ + (0 : Field m) ⬝ᵥ _ = _
  rw [zero_dotProduct,zero_dotProduct,add_dotProduct,dotProduct_add,dotProduct_add,
    cancel,cancel,cancel,C_skew (channel x 2),C_skew (channel x 2),dotProduct_comm (C (channel x 2))]
  unfold energy
  ring

/-- At every positive rate, a matrix without the symmetry requirement
passes even the strict performance test. -/
theorem strict_without_symmetry (hm : 3 ≤ m) {l : ℝ} (hl : 0 < l) :
    ∃ B : Storage m, Strict 0 l B := by
  have hm' : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
  have hr := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hm')
  obtain ⟨Z,g⟩ := green_exists hr (fun _ => poincare hm)
  let B : Storage m := LinearMap.toMatrix' ((6/5:ℝ) • LinearMap.id + (3/(10*l)) • rows Z)
  refine ⟨B,?_⟩
  intro x hx hn
  have hb : B *ᵥ x = (6/5:ℝ) • x + (3/(10*l)) • rows Z x := by
    rw [← Matrix.toLin'_apply]
    simp [B]
  have he : 0 < x ⬝ᵥ x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  have s := supply_energy x
  have act : 4*l*((B *ᵥ x) ⬝ᵥ G 0 x) = 6/5 * (rows Z x ⬝ᵥ G 0 x) := by
    rw [hb,add_dotProduct,smul_dotProduct,smul_dotProduct,generator_orthogonal,
      smul_eq_mul,smul_eq_mul,mul_zero,zero_add]
    field_simp
    ring
  have p (i : Fin (2*m)) : ((B *ᵥ x) (2,i) - 6/5*x (2,i))^2 +
      ((B *ᵥ x) (3,i) - 6/5*x (3,i))^2 = 0 := by
    simp [hb,rows,Matrix.cons_val]
  have h3 : 0 ≤ energy x 3 := by
    unfold energy dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (channel x 3 i)
  rw [performance,s,act,pairing g hx]
  simp only [p,Finset.sum_const_zero,mul_zero,sub_zero]
  rw [dot_channels] at he
  unfold energy at *
  linarith only [he,centered_difference_contraction (channel x 2),h3]

/-- Below the live-symmetric floor, strict performance is still possible
and forces the witness to violate symmetry on live inputs. -/
theorem below_floor (hm : 3 ≤ m) {l : ℝ} (hl : 0 < l)
    (hu : l ≤ Real.sqrt (147/32) * (m:ℝ)^2 / π^2) :
    ∃ B : Storage m, Strict 0 l B ∧ ¬ LiveSymm B := by
  obtain ⟨B,hb⟩ := strict_without_symmetry hm hl
  exact ⟨B,hb,fun hs => hu.not_gt (rate_floor hm ⟨hl,inferInstance,0,B,hs,hb.weak⟩)⟩

end
end Mhd.Kyp.Hall.Model.Cycle
