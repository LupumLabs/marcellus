import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Accumulation

/-! # The gap seen from either maximizing label

The closed inner set is exactly the cancelling pair. Its dipole
attains half the product of its radius and total absolute strength.
Both inner labels maximize the Gaps inverse-cube mass, and all
other labels are negligible by an arbitrarily large factor.
-/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Record Gaps Set

set_option autoImplicit false
noncomputable section

variable {R M t : ℝ} {x : Space} {i j : Fin 6}

def dipole (p : Fin 6 → Space) (q : Fin 6 → ℝ) (s : Finset (Fin 6)) (j : Fin 6) :=
  ∑ i ∈ s, q i • (p i - p j)

/-- The control asked of the inner dipole. The right side is twice
the dipole norm. The strongest left side uses the largest radius. -/
def Strong (p : Fin 6 → Space) (q : Fin 6 → ℝ) (x : Space) (j : Fin 6) : Prop :=
  let s := core p j ‖x-p j‖
  0 < ‖dipole p q s j‖ ∧
    ∀ i ∈ s, (∑ l ∈ s, |q l|) * ‖p j-p i‖ ≤ 2 * ‖dipole p q s j‖

structure Profile (M : ℝ) (p : Fin 6 → Space) (q : Fin 6 → ℝ) (x : Space) (t : ℝ) : Prop where
  radius_pos : 0 < t
  root : Exceptional p q x
  nonisolated : x ∉ isolatedLocus p q
  singular : ¬ Nondegenerate p q x
  peaks : ∀ j, (∀ i, mass p q x i ≤ mass p q x j) ↔ j ∈ pair
  radii : ∀ j ∈ pair, ‖x-p j‖ = t
  core_eq : ∀ j ∈ pair, core p j ‖x-p j‖ = pair
  cancelled : net q pair = 0
  moment : ∀ j ∈ pair, ‖dipole p q pair j‖ = 2
  strong : ∀ j ∈ pair, Strong p q x j
  inner_small : ∀ j ∈ pair, ∀ i ∈ pair, M * ‖p j-p i‖ ≤ t
  outer_far : ∀ j ∈ pair, ∀ i ∉ pair, M*t ≤ ‖p j-p i‖ ∧ M*t ≤ ‖x-p i‖ ∧
    M^3 * mass p q x i ≤ mass p q x j

theorem moment_pair (R : ℝ) (j : Fin 6) :
    ‖dipole (poles R) signs pair j‖ = 2 := by
  rw [dipole,pair,Finset.sum_pair (by decide : (0:Fin 6) ≠ 1)]
  change ‖(1:ℝ) • (poles R 0 - poles R j) + (-1:ℝ) • (poles R 1 - poles R j)‖ = 2
  rw [one_smul,neg_smul,one_smul,← sub_eq_add_neg,sub_sub_sub_cancel_right]
  exact short R

private theorem unit_mass (R : ℝ) (x : Space) (i : Fin 6) :
    mass (poles R) signs x i = 1 / ‖x-poles R i‖^3 := by rw [mass,signs_abs]

private theorem outside_mass (pos : 0 < R) (plane : x 0 = 0) (hm : 1 < M)
    (ht : 0 < t) (big : M*t ≤ R) (rad : ‖x-poles R j‖ = t) (hi : i ∉ pair) :
    M^3 * mass (poles R) signs x i ≤ mass (poles R) signs x j ∧
      mass (poles R) signs x i < mass (poles R) signs x j := by
  have far := big.trans (plane_far pos plane hi)
  have d := pos.trans_le (plane_far pos plane hi)
  have le := (lt_mul_of_one_lt_left ht hm).trans_le far
  have mp := one_pos.trans hm
  rw [unit_mass,unit_mass,rad]
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos d _) (pow_pos ht _),one_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) far 3
  · exact one_div_lt_one_div_of_lt (pow_pos ht _) (pow_lt_pow_left₀ le ht.le (by decide))

theorem profile (hm : 1 < M) (lo : 2*M ≤ t) (hi : M*t ≤ R) (large : 128*R^3 ≤ t^4) :
    ∃ x, Profile M (poles R) signs x t := by
  have mpos := one_pos.trans hm
  have ht : 2 ≤ t := by linarith
  have pt : 0 < t := by linarith
  have sep := (lt_mul_of_one_lt_left pt hm).trans_le hi
  have pos := pt.trans sep
  obtain ⟨x,plane,rad,root,acc,sing⟩ := nonisolated ht sep large
  have dist (j) (hj : j ∈ pair) : ‖x-poles R j‖ = t := by
    rcases pair_iff.mp hj with rfl|rfl
    · exact rad
    · exact (same_radius R plane).trans rad
  have members (j) (hj : j ∈ pair) : core (poles R) j ‖x-poles R j‖ = pair := by
    ext i
    rw [core,Finset.mem_filter,dist j hj]
    refine ⟨fun h => by_contra fun outside => ?_,fun h => ⟨Finset.mem_univ _,(pair_close R hj h).trans ht⟩⟩
    exact sep.not_ge ((pair_far pos hj outside).trans h.2)
  refine ⟨x,pt,root,acc,sing,?_,dist,members,?_,fun j _ => moment_pair R j,?_,?_,?_⟩
  · intro j
    constructor
    · intro big
      exact by_contra fun out => (outside_mass pos plane hm pt hi rad out).2.not_ge (big 0)
    · intro hj i
      by_cases h : i ∈ pair
      · rw [unit_mass,unit_mass,dist j hj,dist i h]
      exact (outside_mass pos plane hm pt hi (dist j hj) h).2.le
  · rw [net,pair,Finset.sum_pair (by decide : (0:Fin 6) ≠ 1)]
    exact add_neg_cancel (1:ℝ)
  · intro j hj
    rw [Strong,members j hj]
    have two : ∑ l ∈ pair, |signs l| = 2 := by
      rw [pair,Finset.sum_pair (by decide : (0:Fin 6) ≠ 1),signs_abs,signs_abs]
      norm_num
    simp only [moment_pair,two]
    exact ⟨by norm_num,fun i h => mul_le_mul_of_nonneg_left (pair_close R hj h) (by norm_num)⟩
  · intro j hj i h
    exact (mul_le_mul_of_nonneg_left (pair_close R hj h) mpos.le).trans (by linarith)
  · exact fun j hj i h => ⟨hi.trans (pair_far pos hj h),hi.trans (plane_far pos plane h),
      (outside_mass pos plane hm pt hi (dist j hj) h).1⟩

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
