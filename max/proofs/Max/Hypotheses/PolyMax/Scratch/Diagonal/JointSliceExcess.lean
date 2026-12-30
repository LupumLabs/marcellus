import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRounds
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuse

/-! # Count only excess donors within one simultaneously admissible family

At each retained start we may leave three donors unpaid. Whenever
a fourth is present, that very family supplies all the repeated rows.
We do not sum incidences witnessed in different families.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceExcess

open JointWeakDeleteGeneric JointMixedNetwork JointMixedStar
  JointSliceRounds JointMixedKept JointMixedNetworkPrice
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n M m R t : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {j : Fin n} {T : Finset Space} {F : Finset (Edge n)}

def excess (T : Finset Space) (F : Finset (Edge n)) :=
  ∑ x ∈ T, ((donors T x F).card - 3)

theorem small (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) :
    2*F.card ≤ 3*T.card + excess T F := by
  rw [JointMixedReuse.double r big sub]
  have pointwise (x) (_ : x ∈ T) : (donors T x F).card ≤ 3 + ((donors T x F).card - 3) := by
    omega
  refine (Finset.sum_le_sum pointwise).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_comm]
  rfl

variable [NeZero n]

theorem old (h : Chain p q j T M m R t F) :
    excess T F ≤ JointMixedReuse.count p q j T R := by
  refine Finset.sum_le_sum fun x _ => ?_
  rcases le_or_gt (donors T x F).card 3 with bound|many
  · omega
  exact (Nat.sub_le ..).trans (Finset.card_le_card (JointMixedReuse.heavy h.rich many))

theorem bound (r : Ready p q) (big : Hub q j) (h : Chain p q j T M m R t F) :
    excess T F ≤ 2*(pool p q j T).card :=
  (old h).trans (JointMixedReuse.lower r big _ _)

/-- Any prescribed set of mixed edges which cannot support a
nonempty chain costs only the round budget. -/
theorem unsupported (M m R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {G : Finset (Edge n)},
      Ready p q → Hub q j → G ⊆ pool p q j T → ∀ t : ℕ,
      (∀ F ⊆ G, Chain p q j T M m R t F → F = ∅) →
      G.card ≤ (t+1)*K*n^56 := by
  obtain ⟨K,test⟩ := JointSliceRounds.price M m R
  refine ⟨K,?_⟩
  intro n _ p q j T G r big sub t fail
  obtain ⟨F,inc,h,pay⟩ := test r big sub t
  simpa only [fail _ inc h,Finset.card_empty,zero_add] using pay

theorem comparison (M m R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n}, Ready p q → Hub q j → ∀ (T : Finset Space) (a : ℕ),
      ∃ F, Chain p q j T M m R (n^a) F ∧
        2*(pool p q j T).card ≤ 3*T.card + excess T F + K*n^(56+a) := by
  obtain ⟨K,h⟩ := JointSliceRounds.full M m R
  refine ⟨2*K,?_⟩
  intro n _ p q j r big T a
  obtain ⟨F,chain,le⟩ := h r big T a
  refine ⟨F,chain,?_⟩
  rw [mul_assoc 2 K]
  have := small r big chain.sub
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceExcess
