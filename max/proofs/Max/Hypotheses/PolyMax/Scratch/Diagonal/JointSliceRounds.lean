import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceStar
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroupPrice

/-! # Repeated tests on nested families with the same retained starts

Every level has all previous fold, walk and four-donor row tests.
Each edge of a later level sees the required simultaneous spatial
populations in the preceding level. No edge removed in an earlier
round can serve in that preceding level. The cost is linear in
the number of rounds.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRounds

open JointWeakDeleteGeneric JointMixedNetwork JointMixedStar JointMixedGroupPrice
  JointSliceStar
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n M m R t : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j : Fin n} {T : Finset Space} {F G : Finset (Edge n)}

def Chain (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (M m R : ℕ) : ℕ → Finset (Edge n) → Prop
  | 0, F => Rich p q j T 0 m R F
  | t+1, F => Rich p q j T 0 m R F ∧
      ∃ G, Chain p q j T M m R t G ∧ Step p q j M G F

theorem Chain.rich (h : Chain p q j T M m R t F) : Rich p q j T 0 m R F := by
  cases t with
  | zero => exact h
  | succ => exact h.1

theorem Chain.sub (h : Chain p q j T M m R t F) : F ⊆ pool p q j T :=
  h.rich.family.mixed

theorem Chain.before (h : Chain p q j T M m R (t+1) F) :
    ∃ G, Chain p q j T M m R t G ∧ Step p q j M G F := h.2

theorem Chain.shorter (h : Chain p q j T M m R t F) {s : ℕ} (le : s ≤ t) :
    Chain p q j T M m R s F := by
  induction s generalizing t F with
  | zero => exact h.rich
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨G,hG,step⟩ := h.before
      exact ⟨h.rich,G,ih hG (Nat.le_of_succ_le_succ le),step⟩

theorem price (M m R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {G : Finset (Edge n)},
      Ready p q → Hub q j → G ⊆ pool p q j T → ∀ t : ℕ,
      ∃ F ⊆ G, Chain p q j T M m R t F ∧ G.card ≤ F.card + (t+1)*K*n^56 := by
  obtain ⟨B,rows⟩ := price_on m R
  obtain ⟨A,cells⟩ := JointSliceStar.cost M
  refine ⟨A+B,?_⟩
  intro n _ p q j T G r big sub t
  induction t with
  | zero =>
    obtain ⟨F,inc,h,le⟩ := rows r big T 0 G sub
    refine ⟨F,inc,h,?_⟩
    simp only [zero_mul,zero_add] at le
    simp only [zero_add,one_mul,add_mul]
    omega
  | succ t ih =>
    obtain ⟨H,inc,h,le⟩ := ih
    obtain ⟨U,step,cu⟩ := cells r big h.sub
    obtain ⟨F,fu,hf,cf⟩ := rows r big T 0 U (step.sub.trans h.sub)
    refine ⟨F,fu.trans (step.sub.trans inc),⟨hf,H,h,step.restrict fu⟩,?_⟩
    simp only [zero_mul,zero_add] at cf
    rw [show (t+1+1)*(A+B)*n^56 = (t+1)*(A+B)*n^56 + A*n^56 + B*n^56 by ring]
    omega

/-- A polynomial number of rounds still costs only a polynomial. -/
theorem full (M m R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (T : Finset Space) (a : ℕ),
      ∃ F, Chain p q j T M m R (n^a) F ∧
        (pool p q j T).card ≤ F.card + K*n^(56+a) := by
  obtain ⟨K,h⟩ := price M m R
  refine ⟨2*K,?_⟩
  intro n _ p q j r big T a
  obtain ⟨F,_,chain,le⟩ := h (T := T) r big (Finset.Subset.refl _) (n^a)
  refine ⟨F,chain,le.trans (Nat.add_le_add_left ?_ _)⟩
  calc
    _ ≤ (2*n^a)*K*n^56 := by
      have := pow_pos (NeZero.pos n) a
      gcongr
      omega
    _ = _ := by rw [pow_add]; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRounds
