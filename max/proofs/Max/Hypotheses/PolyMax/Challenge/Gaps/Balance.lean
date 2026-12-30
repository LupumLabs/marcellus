import Max.Hypotheses.PolyMax.Challenge.Gaps.Kernel

/-! # Monopole balance across a radial gap

The inner sites are replaced by their signed net charge at the center.
The outer sites contribute their field at the center. When both errors
are small the ratio of these leading coefficients fixes the radius
within a factor of two.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gaps

open Electrostatics Conditioned.WeakSite Record Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n} {x : Space}

/-- Closed distance prefix about site `j`. -/
def core (p : Fin n → Space) (j : Fin n) (r : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => ‖p j-p i‖ ≤ r)

def net (q : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, q i

def outer (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (s : Finset (Fin n)) : Space :=
  ∑ i ∈ sᶜ, source (q i) (p j-p i)

/-- Only one maximizing label is needed. Its charge is compared with
the absolute signed net inside the radius to the root. -/
structure Peak (L : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) : Prop where
  big : ∀ i, mass p q x i ≤ mass p q x j
  live : |q j| ≤ (2:ℝ)^L * |net q (core p j ‖x-p j‖)|

def bits (n L : ℕ) := L + Nat.log 2 n + 5
def factor (n L : ℕ) : ℝ := 2 ^ bits n L

theorem factor_ge : 1 ≤ factor n L := one_le_pow₀ (by norm_num)
theorem factor_pos : 0 < factor n L := lt_of_lt_of_le one_pos factor_ge

private theorem factor_budget (n L : ℕ) : 16 * (n:ℝ) * 2^L ≤ factor n L := by
  have le : (n:ℝ) ≤ (2:ℝ)^((Nat.log 2 n).succ) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  rw [pow_succ] at le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 16)) (by positivity : 0 ≤ (2:ℝ)^L)).trans_eq ?_
  rw [factor,bits,pow_add,pow_add]
  ring

private def approx (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j i : Fin n) : Space :=
  if i ∈ core p j ‖x-p j‖ then source (q i) (x-p j) else source (q i) (p j-p i)

private theorem sum_approx (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) :
    ∑ i, approx p q x j i =
      source (net q (core p j ‖x-p j‖)) (x-p j) + outer p q j (core p j ‖x-p j‖) := by
  unfold approx
  rw [sum_ite]
  congr 1
  · simp only [filter_mem_eq_inter,univ_inter,net,source,sum_div,sum_smul]
  · unfold outer
    congr 1
    ext
    simp

private theorem source_error (hx : Equilibrium p q x) (pk : Peak L p q x j)
    (inside : ∀ i ∈ core p j ‖x-p j‖, factor n L * ‖p j-p i‖ ≤ ‖x-p j‖)
    (outside : ∀ i ∉ core p j ‖x-p j‖, factor n L * mass p q x i ≤ mass p q x j)
    (i : Fin n) :
    ‖approx p q x j i - source (q i) (x-p i)‖ ≤
      8 * mass p q x j * ‖x-p j‖ / factor n L := by
  rw [approx,norm_sub_rev,le_div_iff₀ factor_pos]
  have nz := sub_ne_zero.mpr (hx.1 i)
  have nn (a) : 0 ≤ mass p q x a := by unfold mass; positivity
  split_ifs with hit
  · have sub : (x-p i)-(x-p j) = p j-p i := by abel
    have near : ‖(x-p i)-(x-p j)‖ ≤ ‖x-p j‖ := by
      rw [sub]
      exact (mem_filter.mp hit).2
    have h := source_diff (q i) nz (sub_ne_zero.mpr (hx.1 j)) near
    rw [sub] at h
    refine (mul_le_mul_of_nonneg_right h factor_pos.le).trans ?_
    change 8 * mass p q x i * _ * _ ≤ _
    rw [mul_assoc, mul_comm ‖p j-p i‖]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pk.big i) (by norm_num))
      (inside i hit) (mul_nonneg factor_pos.le (norm_nonneg _)) (by have := nn j; positivity)
  · have far : ‖x-p j‖ < ‖p j-p i‖ := lt_of_not_ge fun le => hit (mem_filter.mpr ⟨mem_univ _,le⟩)
    have sub : (x-p i)-(p j-p i) = x-p j := by abel
    have near : ‖(x-p i)-(p j-p i)‖ ≤ ‖p j-p i‖ := by rw [sub]; exact far.le
    have h := source_diff (q i) nz (norm_pos_iff.mp ((norm_nonneg _).trans_lt far)) near
    rw [sub] at h
    refine (mul_le_mul_of_nonneg_right h factor_pos.le).trans ?_
    change 8 * mass p q x i * _ * _ ≤ _
    rw [show 8 * mass p q x i * ‖x-p j‖ * factor n L =
      8 * (factor n L * mass p q x i) * ‖x-p j‖ by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (outside i hit) (by norm_num)) (norm_nonneg _)

private theorem total_error (hx : Equilibrium p q x) (pk : Peak L p q x j)
    (inside : ∀ i ∈ core p j ‖x-p j‖, factor n L * ‖p j-p i‖ ≤ ‖x-p j‖)
    (outside : ∀ i ∉ core p j ‖x-p j‖, factor n L * mass p q x i ≤ mass p q x j) :
    ‖source (net q (core p j ‖x-p j‖)) (x-p j) + outer p q j (core p j ‖x-p j‖)‖ ≤
      ‖source (net q (core p j ‖x-p j‖)) (x-p j)‖ / 2 := by
  have eq : ∑ i, source (q i) (x-p i) = 0 := by
    simpa only [field,weight,source,dist_eq_norm] using hx.2
  have err := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ => source_error hx pk inside outside i)
  rw [sum_sub_distrib,eq,sub_zero,sum_approx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at err
  refine err.trans ?_
  have dz := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1 j))
  rw [norm_source _ (sub_ne_zero.mpr (hx.1 j)),mass]
  have h := mul_le_mul_of_nonneg_left pk.live (by positivity : 0 ≤ 16 * (n:ℝ))
  rw [← mul_assoc] at h
  have le := h.trans (mul_le_mul_of_nonneg_right (factor_budget n L) (abs_nonneg _))
  have hf := factor_pos (n := n) (L := L)
  field_simp
  nlinarith only [le]

/-- The product of the outer norm and the squared radius lies between
one half and three halves of the absolute inner charge. -/
theorem balance (hx : Equilibrium p q x) (pk : Peak L p q x j)
    (inside : ∀ i ∈ core p j ‖x-p j‖, factor n L * ‖p j-p i‖ ≤ ‖x-p j‖)
    (outside : ∀ i ∉ core p j ‖x-p j‖, factor n L * mass p q x i ≤ mass p q x j) :
    let s := core p j ‖x-p j‖
    |net q s| ≤ 2 * ‖outer p q j s‖ * ‖x-p j‖^2 ∧
      2 * ‖outer p q j s‖ * ‖x-p j‖^2 ≤ 3 * |net q s| := by
  let s := core p j ‖x-p j‖
  have rev := abs_norm_sub_norm_le (source (net q s) (x-p j)) (-outer p q j s)
  rw [sub_neg_eq_add,norm_neg] at rev
  have rel := rev.trans (total_error hx pk inside outside)
  rw [norm_source _ (sub_ne_zero.mpr (hx.1 j)),abs_le] at rel
  have dz := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1 j))
  field_simp at rel
  change |net q s| ≤ 2 * ‖outer p q j s‖ * ‖x-p j‖^2 ∧ _
  constructor <;> nlinarith only [rel.1,rel.2]

end
end Max.Hypotheses.PolyMax.Challenge.Gaps
