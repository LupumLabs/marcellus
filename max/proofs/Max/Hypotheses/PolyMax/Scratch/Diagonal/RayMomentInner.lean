import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentBase

/-! # The interior approximation, including crossing pairs

All displacements are based at the same nearest centre. A crossing
edge has length at least r/(2ε), because one endpoint is deep inside
and the other is in the far exterior. Its exact response is therefore
an ε-fraction of the interior transport allowance. This argument does
not require assuming either endpoint nonzero as a vector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentInner

open RayMomentBase RaySignedPlan RaySignedCloud RayCrossover RaySplit Finset

set_option autoImplicit false
noncomputable section

variable {n l k : ℕ} {p : Fin n → Space} {x c : Space} {s : Finset (Fin n)}
  {ε C : ℝ} {i j : Fin n}

def Quiet (p : Fin n → Space) (x c : Space) (s : Finset (Fin n)) (ε : ℝ) :=
  Layout p x c s ∧ 0 ≤ ε ∧ 32*ε ≤ 1 ∧ ∀ i, tail (dist x c) (dist c (p i)) ≤ ε

theorem near (h : Quiet p x c s ε) (hi : i ∈ s) :
    ‖x-p i-(x-c)‖ ≤ 16*ε*dist x c := by
  rw [show x-p i-(x-c) = c-p i by abel,← dist_eq_norm]
  exact RayEuler.near_rate h.1.pos dist_nonneg (h.1.near _ hi) (h.2.2.2 i)

theorem crossing (h : Quiet p x c s ε) (hi : i ∈ s) (hj : j ∉ s) :
    dist x c ≤ 2*ε*dist (p i) (p j) := by
  have out := h.1.far j (mem_compl.mpr hj)
  have u := near h hi
  rw [show x-p i-(x-c) = c-p i by abel,← dist_eq_norm] at u
  have half : dist c (p i) ≤ dist x c / 2 := by
    linarith only [u,mul_le_mul_of_nonneg_right h.2.2.1 h.1.pos.le]
  have le : dist c (p j) ≤ 2*dist (p i) (p j) := by
    linarith only [dist_triangle c (p i) (p j),out,half,h.1.pos]
  have a := h.2.2.2 j
  have pos : 0 < dist c (p j) := by linarith only [out,h.1.pos]
  rw [← RayCrossover.flip,small pos h.1.pos.le (by linarith only [out,h.1.pos]),
    div_le_iff₀ pos] at a
  linarith only [a,mul_le_mul_of_nonneg_left le h.2.1]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Space → E}

theorem single (b : Bounds K (k+3) C) (h : Quiet p x c s ε) (hi : i ∈ s) :
    dist x c^k * ‖K (x-p i) - K (x-c)‖ ≤ 16*C*ε / dist x c^3 := by
  have rp := h.1.pos
  have cp := zero_lt_one.trans_le b.one
  have v := b.difference rp (x-p i) (x-c) (by rw [← dist_eq_norm]; exact h.1.least _)
    (by rw [← dist_eq_norm])
  refine (mul_le_mul_of_nonneg_left (v.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (near h hi) cp.le) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add _ (k+3),pow_add _ k]
  field_simp

theorem across (b : Bounds K (k+3) C) (h : Quiet p x c s ε)
    (long : dist x c ≤ 2*ε*dist (p i) (p j)) :
    dist x c^k * ‖K (x-p i)-K (x-p j)‖ ≤ 4*C*ε*dist (p i) (p j) / dist x c^4 := by
  have rp := h.1.pos
  have cp := zero_lt_one.trans_le b.one
  have ub (m) := b.value rp (x-p m) (by rw [← dist_eq_norm]; exact h.1.least _)
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (ub i) (ub j))) (by positivity : 0 ≤ dist x c^k)).trans ?_
  rw [pow_add]
  field_simp
  linarith only [long]

theorem transfer (b : Bounds K (k+3) C) (h : Quiet p x c s ε)
    (a : Plan n l) {j : Fin l} (hj : j ∈ inner a s) :
    dist x c^k * ‖K (x-p (a.left j))-K (x-p (a.right j)) -
      fderiv ℝ K (x-c) (shift p a s j)‖ ≤
      4*C*ε*dist (p (a.left j)) (p (a.right j)) / dist x c^4 := by
  rw [shift]
  split
  · rename_i hs
    have rp := h.1.pos
    have cp := zero_lt_one.trans_le b.one
    have ep := h.2.1
    have high := b.linearize rp ep h.2.2.1 (x-c) _ _ (dist_eq_norm ..).symm
      (near h hs.1) (near h hs.2)
    rw [show x-p (a.left j)-(x-p (a.right j)) = p (a.right j)-p (a.left j) by abel,
      ← dist_eq_norm (p (a.right j)),dist_comm (p (a.right j))] at high
    refine (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ dist x c^k)).trans ?_
    rw [pow_add _ (k+3),pow_add _ k]
    field_simp
    exact le_mul_of_one_le_right (by positivity) (by norm_num)
  rename_i no
  rw [map_zero,sub_zero]
  apply across b h
  rcases (mem_filter.mp hj).2 with u|u
  · exact crossing h u (fun v => no ⟨u,v⟩)
  rw [dist_comm (p (a.left j))]
  exact crossing h u (fun v => no ⟨v,u⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentInner
