import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchTrap

/-! # An occupied component with a controlled fold has rank at most one

The component may be singular. A weak axial direction and quantitative
transverse gain suffice when the chord remainders have one sign. The
converse forces a bad transverse direction or a failed fold test at
every root of any component with rank at least two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRank

open Electrostatics Conditioned Component SplitScale BranchCount BranchCone BranchFold BranchTrap
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L d M j D : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x e : Space} {κ : ℝ} {A : Set Space} {active : ∃ i, q i ≠ 0} {fee : ℕ → ℕ}

theorem free (pay : Supported fee) : fee 1 = 0 := by
  have h := pay 1 (by decide)
  by_contra! pos
  exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) pos).not_ge h

theorem at_most_one (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j)
    (hx : x ∈ A) (root : Equilibrium p q x) (t : Transverse p q x e L) (w : Weak p q x e M)
    (hd : 0 < d) (le : L+d ≤ M) (fold : Fold p q x e L d κ)
    (low : slope p q x ≤ (2:ℝ)^M * (κ * reach p x (L+d))) (fine : 2*M+24 ≤ 2^j)
    (D : ℕ) : Tree.rank fee (children p active (roots p q)) D j A ≤ 1 := by
  have pos := (slope_pos active root.1).trans_le low
  have hk := pos_of_mul_pos_left (pos_of_mul_pos_right pos (by positivity))
    (reach_pos root.1 _).le
  refine two pay a (local_count active root.1 t (weaken w le) hd fold hk ?_) D
  intro y hy
  rw [label p active (roots p q) a hx] at hy
  exact (trapped active root t w hd le fold low fine hy).le

theorem weak_axis (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j)
    (hx : x ∈ A) (high : 0 < Tree.rank fee (children p active (roots p q)) D j A)
    (fine : 2*M+28 ≤ 2^j) : ∃ e, Weak p q x e M :=
  direction (Split.obstruction a (free pay) high (by omega) x hx)

/-- The test is allowed to depend on the weak axis supplied by the conclusion. -/
theorem obstruction (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j)
    (hx : x ∈ A) (root : Equilibrium p q x)
    (high : 1 < Tree.rank fee (children p active (roots p q)) D j A)
    (fine : 2*M+28 ≤ 2^j) :
    ∃ e, Weak p q x e M ∧ ∀ (L d : ℕ) (κ : ℝ), 0 < d → L+d ≤ M →
      slope p q x ≤ (2:ℝ)^M * (κ * reach p x (L+d)) →
      ¬ (Transverse p q x e L ∧ Fold p q x e L d κ) := by
  obtain ⟨e,h⟩ := weak_axis pay a hx (Nat.zero_lt_one.trans high) fine
  refine ⟨e,h,?_⟩
  rintro L d κ hd le low ⟨t,fold⟩
  exact high.not_ge (at_most_one pay a hx root t h hd le fold low (by omega) D)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRank
