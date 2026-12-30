import Max.Hypotheses.PolyMax.Challenge
import Max.Hypotheses.PolyMax.Conditioned
import Max.Hypotheses.PolyMax.Realization.Bounds

/-! # The price of retaining the cubic examples

Many roots can be badly conditioned even at globally regular integer
inputs with all tetrahedra nonflat. The same input works at every
precision. A second estimate allows replacement by a different input.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open Conditioned Realization

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem exponent {C d : ℕ} (h : Bound (fun n => C * n^d)) : 3 ≤ d :=
  exponent_ge_three ((bound_iff_isolated _).mp h)

private theorem sample {C : Certificate n m} (pass : C.Valid) :
    Nonempty (Fin m ↪ isolatedLocus (sites C) (charges C)) := by
  obtain ⟨x,hx,reg⟩ := pass.roots
  have sub (i) : x i ∈ isolatedLocus (sites C) (charges C) :=
    ⟨(reg i).1,(reg i).isolated.mono fun _ f e => f e.2⟩
  exact ⟨⟨fun i => ⟨x i, sub i⟩, fun _ _ e => hx (congrArg Subtype.val e)⟩⟩

/-- A single certificate forces a deficit at every precision. -/
theorem unresolved {C : Certificate n m} (pass : C.Valid) (L : ℕ) :
    ∃ S : Finset Space, m ≤ S.card + budget n L ∧ ∀ x ∈ S,
      x ∈ nondegenerateEquilibria (charges C) (sites C) ∧
      ∃ v, (2:ℝ)^L * ‖fderiv ℝ (field (sites C) (charges C)) x v‖ <
        slope (sites C) (charges C) x * ‖v‖ := by
  classical
  obtain ⟨x,hx,reg⟩ := pass.roots
  let T := Finset.univ.image x
  have good (y) (hy : y ∈ T) : Nondegenerate (sites C) (charges C) y := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact reg j
  have active : ∃ j, charges C j ≠ 0 :=
    ⟨⟨0,pass.1⟩,Int.cast_ne_zero.mpr (pass.2.2.1 _)⟩
  let P := SlopeResolved (sites C) (charges C) L
  have resolved := count active (T.filter P) (fun _ h => (Finset.mem_filter.mp h).2)
  have size : T.card = m := by simp [T,Finset.card_image_of_injective _ hx]
  refine ⟨T.filter (fun y => ¬ P y),?_,?_⟩
  · have split := T.card_filter_add_card_filter_not P
    omega
  · intro y hy
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hy
    refine ⟨mem_nondegenerate_iff.mpr (good y mem),?_⟩
    by_contra! gain
    exact bad ⟨(good y mem).1,gain⟩

/-- Any coefficient cutoff may be imposed before choosing the array. -/
theorem cubic_test (hn : 8 ≤ n) (h : ℕ) :
    ∃ (m : ℕ) (C : Certificate n m), (n-3)^3 ≤ 96*m + 16*n ∧ C.Valid ∧
      RegularPosition (sites C) (charges C) ∧ DistinctSums (h+1) (charges C) := by
  let u := n/4-1
  obtain ⟨C,cert,_⟩ := tight_certificate (show 3 ≤ u+2 by unfold u; omega)
    (show 4*(u+2) ≤ n+4 by unfold u; omega)
  obtain ⟨a⟩ := sample cert.valid
  have inj := latticeSite_injective.comp cert.valid.2.1
  obtain ⟨D,pass,regular,sums,_⟩ := model (h+1) cert.valid.1 inj
    (q := charges C) (fun i => Int.cast_ne_zero.mpr (cert.valid.2.2.1 i)) a
  refine ⟨_,D,?_,pass,regular,sums⟩
  have lo : n-3 ≤ 4*(u+1) := by unfold u; omega
  have hi : 4*(u+1) ≤ n := by unfold u; omega
  exact (Nat.pow_le_pow_left lo 3).trans ((cluster_identity u).le.trans (by omega))

/-- A replacement retaining at least 1/b of the cubic count pays for it
in precision, even with unrestricted positions and strengths. -/
theorem retention_cost (L b : ℕ) (T : Finset Space) (active : ∃ j, q j ≠ 0)
    (good : ∀ x ∈ T, SlopeResolved p q L x)
    (large : (n-3)^3 ≤ 96 * (b*T.card) + 16*n) :
    (n-3)^3 ≤ 96*b*constant*n*(L+1)^3 + 16*n := by
  have le := (count active T good).trans (budget_le n L)
  rw [show 96*b*constant*n*(L+1)^3 = 96*(b*(constant*n*(L+1)^3)) by ring]
  exact large.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) _)

end
end Max.Hypotheses.PolyMax.Challenge
