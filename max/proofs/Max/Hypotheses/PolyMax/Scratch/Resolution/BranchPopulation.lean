import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchEigen

/-! # A uniform count allowing one collapsed derivative direction

The protected population includes every root satisfying a quantitative
first-order test, and every root with one tested eigenvector even if
the eigenvalue vanishes. There is an absolute C such that the count
is at most C n (L+W+1)^3. No height or regularity hypothesis is needed
for these roots or the rest of the array.

The estimate also counts unprotected roots sharing a component with a
protected one at the specified precision. The remaining candidates
are in components with no such witness.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPopulation

open Electrostatics Component BranchCount BranchPhysical BranchEigen Set

set_option autoImplicit false
noncomputable section

variable {n L W j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}

/-- First doubled precision sufficient for the two-root estimate. -/
def level (L W : ℕ) := Nat.clog 2 (2*L+4*W+86)

theorem fine (L W : ℕ) : 2*L+4*W+86 ≤ 2^(level L W) :=
  Nat.le_pow_clog (by decide) _

theorem size (L W : ℕ) : 2^(level L W) + 1 ≤ 172 * (L+W+1) := by
  have low := fine L W
  have pos : 0 < level L W := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no] at low
    omega
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < 2*L+4*W+86 by omega)
  have eq : 2^(level L W) = 2^(level L W).pred * 2 := by
    rw [← pow_succ]
    exact congrArg (fun i : ℕ => 2^i) (Nat.succ_pred_eq_of_pos pos).symm
  change 2^(level L W).pred < _ at h
  omega

/-- Actual roots in components containing at least one protected observation. -/
def covered (p : Fin n → Space) (q : Fin n → ℝ) (L W : ℕ) :=
  {y | ∃ x, Protected p q x L W ∧ y ∈ cluster p q x (level L W)}

theorem inclusion (active : ∃ i, q i ≠ 0) :
    {x | Protected p q x L W} ⊆ covered p q L W :=
  fun x hx => ⟨x,hx,mem_connectedComponentIn (core_small active (root_core active hx.1)),hx.1⟩

theorem charge (p : Fin n → Space) (active : ∃ i, q i ≠ 0) (L W : ℕ) :
    (covered p q L W).encard ≤
      ↑((nodes p active {x | Protected p q x L W} (level L W)).card * 2 : ℕ) := by
  let U := {x | Protected p q x L W}
  let s := nodes p active U (level L W)
  have sub : covered p q L W ⊆ ⋃ A ∈ s, A ∩ roots p q := by
    rintro y ⟨x,h,hy⟩
    exact mem_iUnion₂.mpr ⟨_,(member p active U).mpr ⟨x,⟨h,root_core active h.1⟩,rfl⟩,hy⟩
  have each (A) (ha : A ∈ s) : (A ∩ roots p q).encard ≤ 2 := by
    obtain ⟨x,⟨hx,_⟩,rfl⟩ := (member p active U).mp ha
    exact count active hx (fine L W)
  apply (encard_le_encard sub).trans
  apply (s.set_encard_biUnion_le (fun A => A ∩ roots p q)).trans
  exact (Finset.sum_le_card_nsmul s _ 2 each).trans_eq
    (by rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat])

theorem bound :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L W : ℕ,
      (covered p q L W).encard ≤ ↑(C*n * (L+W+1)^3 : ℕ) := by
  obtain ⟨C,bd⟩ := Component.bound
  refine ⟨2*C*172^3,?_⟩
  intro n _ p q active L W
  let U := {x | Protected p q x L W}
  have b := bd p active U (level L W)
  rw [(Component.finite p active U _).encard_eq_coe_toFinset_card,ENat.coe_le_coe] at b
  refine (charge p active L W).trans (ENat.coe_le_coe.mpr ?_)
  calc
    _ ≤ C*n * (2^(level L W)+1)^3 * 2 := Nat.mul_le_mul_right _ b
    _ ≤ C*n * (172*(L+W+1))^3 * 2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size L W) _))
    _ = _ := by ring

/-- The uniform population bound in single-point terms only. -/
theorem protected_bound :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L W : ℕ,
      {x | Protected p q x L W}.encard ≤ ↑(C*n * (L+W+1)^3 : ℕ) := by
  obtain ⟨C,bd⟩ := bound
  refine ⟨C,?_⟩
  intro n _ p q active L W
  exact (encard_le_encard (inclusion active)).trans (bd p active L W)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPopulation
