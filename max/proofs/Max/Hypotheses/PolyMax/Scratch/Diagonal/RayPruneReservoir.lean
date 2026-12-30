import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirSpan

/-! # One shared set of receiver labels for every sender outside it

After k disjoint choices, one pool of at most k times the number
of measurements can replace any other column. Each replacement
uses a signed fraction of at most 1/k of any pool column. The
measurements, including their normalizations, are arbitrary.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoir

open Finset RayPruneReservoirBasis RayPruneReservoirSpan
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] {X : I → D → ℝ} {S : Finset I}
  {i : I} {k : ℕ}

def Keeps (X : I → D → ℝ) (S : Finset I) (k : ℕ) :=
  ∀ i ∉ S, ∃ w : I → ℝ, (∀ a, |w a| ≤ 1) ∧ (∀ a ∉ S, w a = 0) ∧
    ∀ r, ∑ a, w a * X a r = (k : ℝ) * X i r

theorem step (ok : Keeps X S k) :
    ∃ T, T.card ≤ S.card + Fintype.card D ∧ Keeps X T (k+1) := by
  obtain ⟨g,h⟩ := select X Sᶜ
  have apart : pool g ⊆ Sᶜ := subset h
  refine ⟨S ∪ pool g,(card_union_le _ _).trans (Nat.add_le_add_left (size g) _),?_⟩
  intro i hi
  have no : i ∉ S := fun mem => hi (mem_union_left _ mem)
  obtain ⟨u,small,away,eq⟩ := ok i no
  obtain ⟨v,small',away',eq'⟩ := RayPruneReservoirSpan.span h (mem_compl.mpr no)
  refine ⟨fun a => u a + v a,fun a => ?_,fun a miss => ?_,fun r => ?_⟩
  · change |u a + v a| ≤ 1
    by_cases mem : a ∈ S
    · rw [away' a (fun h => mem_compl.mp (apart h) mem),add_zero]
      exact small a
    rw [away a mem,zero_add]
    exact small' a
  · change u a + v a = 0
    rw [away a (fun h => miss (mem_union_left _ h)),away' a
      (fun h => miss (mem_union_right _ h)),add_zero]
  simp only [add_mul,sum_add_distrib,eq,eq',Nat.cast_succ,one_mul]

theorem select_all (X : I → D → ℝ) (k : ℕ) :
    ∃ S, S.card ≤ k * Fintype.card D ∧ Keeps X S k := by
  induction k with
  | zero =>
    exact ⟨∅,by simp,fun _ _ => ⟨0,by simp,by simp,by simp⟩⟩
  | succ k ih =>
    obtain ⟨S,low,h⟩ := ih
    obtain ⟨T,len,ok⟩ := step h
    exact ⟨T,len.trans (by rw [Nat.succ_mul]; exact Nat.add_le_add_right low _),ok⟩

omit [Fintype D] in
theorem coefficients (ok : Keeps X S k) (kp : 0 < k) (hi : i ∉ S) :
    ∃ w : I → ℝ, (∀ a, (k : ℝ) * |w a| ≤ 1) ∧ (∀ a ∉ S, w a = 0) ∧
      ∀ r, ∑ a, w a * X a r = X i r := by
  obtain ⟨v,small,away,eq⟩ := ok i hi
  have pos : (0:ℝ) < k := by exact_mod_cast kp
  refine ⟨fun a => v a / (k:ℝ),fun a => ?_,fun a ha => by simp [away a ha],fun r => ?_⟩
  · rw [abs_div,abs_of_pos pos,mul_div_cancel₀ _ pos.ne']
    exact small a
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv]
  rw [← Finset.sum_mul,eq,← div_eq_mul_inv,mul_comm,mul_div_cancel_right₀ _ pos.ne']

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoir
