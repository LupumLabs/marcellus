import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatBoundary

/-! # A finite population bound from the quadratic model at a flat root

If the normalized quadratic produces each m-th coordinate power at
coefficient cost at most 2^W, the entire small-field component contains
at most m³ roots. In particular fourth-power identities give at most
64 roots and at most six units of occupied branching rank, even on a
singular array. There is no assumption of root separation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCount

open Electrostatics Conditioned Component SplitScale BranchSpectrum BranchPhysical BranchCount
open BranchFlatMoment BranchFlatIdeal BranchFlatNormal BranchFlatBoundary Set

set_option autoImplicit false
noncomputable section

variable {n m W j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {A : Set Space} {live : ∃ i, q i ≠ 0} {fee : ℕ → ℕ}

/-- The signed-moment count works in the whole closed comparison ball. -/
theorem local_count (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+m))) (control : Control (leading p q x) m W)
    {ι : Type} [Fintype ι] {y : ι → Space} (inj : Function.Injective y)
    (zero : ∀ i, field p q (y i) = 0) (near : ∀ i, dist x (y i) ≤ reach p x (W+m)) :
    Fintype.card ι ≤ m^3 := by
  let v (i : ι) := localPoint p x (W+m) (y i)
  have undo' (i : ι) : x + reach p x (W+m) • v i = y i := undo root.1 _ _
  have mono : Function.Injective v := by
    intro i k eq
    apply inj
    rw [← undo' i,← undo' k,eq]
  have box : UnitBox v := by
    intro i a
    apply BranchFlatKernel.coordinate
    rw [show v i = localPoint p x (W+m) (y i) from rfl,size root.1]
    exact (div_le_one (reach_pos root.1 _)).mpr (near i)
  have cost := zeros box active root flat (fun i => (congrArg (field p q) (undo' i)).trans (zero i))
  refine BranchFlatIdeal.count control mono box cost ?_
  apply lt_of_le_of_lt _ (small_radius (W+m))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity) (by positivity)

theorem component (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+m))) (control : Control (leading p q x) m W)
    (fine : 2*level (W+m)+24 ≤ 2^j) : (cluster p q x j).encard ≤ ↑(m^3 : ℕ) := by
  by_contra! high
  have many : ↑(m^3+1 : ℕ) ≤ (cluster p q x j).encard := by
    rw [Nat.cast_add,Nat.cast_one,ENat.add_one_le_iff (ENat.coe_ne_top _)]
    exact high
  obtain ⟨T,sub,card⟩ := exists_subset_encard_eq many
  letI := (finite_of_encard_eq_coe card).fintype
  have mem (y : T) := sub y.property
  have bound := local_count active root flat control (y := fun y : T => y.val)
    Subtype.val_injective (fun y => (mem y).2.2)
    (fun y => (trapped active root flat control fine (mem y).1).le)
  rw [encard,ENat.card_eq_coe_fintype_card,Nat.cast_inj] at card
  omega

theorem certified (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+m))) (gen : Generated (leading p q x) m W)
    (fine : 2*level (W+m)+24 ≤ 2^j) : (cluster p q x j).encard ≤ ↑(m^3 : ℕ) :=
  component active root flat gen.control fine

theorem rank (pay : Supported fee) (a : A ∈ nodes p live (roots p q) j)
    (hx : x ∈ A) (root : Equilibrium p q x)
    (flat : Flat p q x (level (W+4))) (control : Control (leading p q x) 4 W)
    (fine : 2*level (W+4)+24 ≤ 2^j) (D : ℕ) :
    Tree.rank fee (children p live (roots p q)) D j A ≤ 6 := by
  have le := BranchCount.lower pay a D
  rw [label p live (roots p q) a hx] at le ⊢
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (ENat.coe_le_coe.mp (le.trans (component live root flat control fine)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCount
