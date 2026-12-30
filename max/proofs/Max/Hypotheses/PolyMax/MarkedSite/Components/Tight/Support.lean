import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Alternative

/-! # Tight sections in a finite incidence system

Delete each section at which an equal-total integer certificate can
give a strict inequality. One certificate is simultaneously strict
on all deleted sections. It can absorb any new inequalities imposed
only on the remaining sections, without changing the total deficit.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Finset

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- A section is tight if every certificate of equal totals is an
equality there. No physical points are used in this finite test. -/
def Tight (P : Finset ι → Prop) (A : Finset ι) : Prop :=
  P A ∧ ∀ α β : ι → ℕ,
    (∀ B, P B → ∑ i ∈ B, β i ≤ ∑ i ∈ B, α i) →
    ∑ i, α i = ∑ i, β i → ∑ i ∈ A, α i = ∑ i ∈ A, β i

namespace Tight

variable {P : Finset ι → Prop} {A : Finset ι}

private theorem simultaneous (P : Finset ι → Prop) (s : Finset (Finset ι)) :
    ∃ α β : ι → ℕ, (∀ A, P A → ∑ i ∈ A, β i ≤ ∑ i ∈ A, α i) ∧
      ∑ i, α i = ∑ i, β i ∧
      ∀ A ∈ s, P A → ¬Tight P A → ∑ i ∈ A, β i < ∑ i ∈ A, α i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ _ => le_rfl,rfl,by simp⟩
  | @insert A s _ ih =>
    obtain ⟨α,β,good,eq,strict⟩ := ih
    by_cases dead : P A ∧ ¬Tight P A
    · have ex : ∃ a b : ι → ℕ, (∀ B, P B → ∑ i ∈ B, b i ≤ ∑ i ∈ B, a i) ∧
          ∑ i, a i = ∑ i, b i ∧ ∑ i ∈ A, a i ≠ ∑ i ∈ A, b i := by
        by_contra! h
        exact dead.2 ⟨dead.1,h⟩
      obtain ⟨a,b,valid,same,ne⟩ := ex
      refine ⟨α+a,β+b,fun B hB => ?_,?_,fun B hB hb out => ?_⟩
      · simp only [Pi.add_apply,sum_add_distrib]
        exact Nat.add_le_add (good _ hB) (valid _ hB)
      · simp only [Pi.add_apply,sum_add_distrib,eq,same]
      simp only [Pi.add_apply,sum_add_distrib]
      rcases mem_insert.mp hB with rfl|mem
      · exact Nat.add_lt_add_of_le_of_lt (good _ hb) (lt_of_le_of_ne (valid _ hb) ne.symm)
      exact Nat.add_lt_add_of_lt_of_le (strict _ mem hb out) (valid _ hb)
    refine ⟨α,β,good,eq,fun B hB hb out => ?_⟩
    rcases mem_insert.mp hB with rfl|mem
    · exact False.elim (dead ⟨hb,out⟩)
    exact strict _ mem hb out

/-- Add a common certificate on both sides, retaining every inequality
on the original system. -/
theorem extend {a b : ι → ℕ}
    (dom : ∀ A, Tight P A → ∑ i ∈ A, b i ≤ ∑ i ∈ A, a i) :
    ∃ α β : ι → ℕ, (∀ A, P A → ∑ i ∈ A, β i ≤ ∑ i ∈ A, α i) ∧
      ∑ i, α i = ∑ i, β i ∧
      ∀ A, P A → ∑ i ∈ A, (β+b) i ≤ ∑ i ∈ A, (α+a) i := by
  classical
  obtain ⟨u,v,good,eq,strict⟩ := simultaneous P univ
  let t := ∑ i, b i
  refine ⟨fun i => t*u i,fun i => t*v i,fun A hA => ?_,?_,fun A hA => ?_⟩
  · simp only [← mul_sum]
    exact Nat.mul_le_mul_left _ (good _ hA)
  · simp only [← mul_sum,eq]
  simp only [Pi.add_apply,sum_add_distrib,← mul_sum]
  by_cases hit : Tight P A
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ (good _ hA)) (dom _ hit)
  have lt := Nat.mul_le_mul_left t (strict A (mem_univ _) hA hit)
  rw [Nat.mul_succ] at lt
  have le : ∑ i ∈ A, b i ≤ t := sum_le_sum_of_subset (subset_univ A)
  omega

/-- An inequality on the tight sections with equal totals is again an
equality there. In particular there is no further round of deletions. -/
theorem stable (hit : Tight P A) {a b : ι → ℕ}
    (dom : ∀ B, Tight P B → ∑ i ∈ B, b i ≤ ∑ i ∈ B, a i) (eq : ∑ i, a i = ∑ i, b i) :
    ∑ i ∈ A, a i = ∑ i ∈ A, b i := by
  obtain ⟨α,β,good,same,all⟩ := extend dom
  have full := hit.2 _ _ all (by simp only [Pi.add_apply,sum_add_distrib,same,eq])
  simpa only [Pi.add_apply,sum_add_distrib,hit.2 _ _ good same,add_right_inj] using full

/-- Incidence columns on the tight family are either identical or
incomparable under inclusion. -/
theorem reverse {i j : ι} (inc : ∀ A, Tight P A → i ∈ A → j ∈ A)
    (hit : Tight P A) (mem : j ∈ A) : i ∈ A := by
  classical
  let unit (u k : ι) : ℕ := if k = u then 1 else 0
  have dom (B) (hB : Tight P B) : ∑ k ∈ B, unit i k ≤ ∑ k ∈ B, unit j k := by
    by_cases h : i ∈ B
    · simp [unit,h,inc _ hB h]
    simp [unit,h]
  have total (u) : ∑ k, unit u k = 1 := by
    rw [sum_eq_single_of_mem u (mem_univ _) (fun k _ h => if_neg h)]
    exact if_pos rfl
  by_contra out
  simpa [unit,mem,out] using stable hit dom ((total j).trans (total i).symm)

end Tight
end Max.Hypotheses.PolyMax.MarkedSite.Components
