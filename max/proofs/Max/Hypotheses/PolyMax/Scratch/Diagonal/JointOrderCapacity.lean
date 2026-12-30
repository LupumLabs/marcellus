import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderAngle

/-! # Sum the angular restriction over distinct pairs

An ordered pair is counted here if either endpoint has a visible
transfer to the other endpoint. The two choices of direction are
included, as in the original donor excess. For a budget of 3+K
eligible sites, the total excess on these pairs is at most 4 K |T|.
The estimate counts every actual user, including invisible ones.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCapacity

open JointWeakDeleteGeneric JointMixedNetwork JointMixedStar JointMixedMate
open JointMixedGroupPrice JointOrderStar JointOrderSides JointOrderReuse JointOrderAngle Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space}

def linked (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (x y : Space) :=
  y ∈ neighbors p q j T F x ∨ x ∈ neighbors p q j T F y

def tally (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x y : Space) :=
  (users p q j T F x y).card - 3

def paid (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (K : ℕ) (x y : Space) :=
  if linked p q j T F x y ∧ (eligible p q j x y (2*n^17)).card ≤ 3 + K
  then tally p q j T F x y else 0

def due (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (K : ℕ) :=
  ∑ x ∈ T, (diverse p q j T F x +
    ∑ y ∈ T, (tally p q j T F x y - paid p q j T F K x y))

theorem unpaid (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T (2*n^17) F) (K : ℕ) :
    0 < tally p q j T F x y - paid p q j T F K x y ↔
      (∃ d, JointOrderFour.Shared p q j T F d x y) ∧
      (¬linked p q j T F x y ∨ 3+K < (eligible p q j x y (2*n^17)).card) ∧
      users p q j T F x y ⊆ eligible p q j x y (2*n^17) := by
  rw [← JointOrderRows.iff_four,paid,tally]
  have sub' := both r big sub good x y
  split <;> grind

theorem account (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (K : ℕ) :
    bill p q j T F = due p q j T F K + ∑ x ∈ T, ∑ y ∈ T, paid p q j T F K x y := by
  unfold JointOrderReuse.bill due
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [add_assoc,← sum_add_distrib,add_comm _ (diverse ..)]
  apply congrArg (fun z => diverse p q j T F x + z)
  refine sum_congr rfl fun y _ => ?_
  change tally p q j T F x y = _
  unfold paid
  split <;> simp

theorem limited (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (K : ℕ) (f : Space → Space → ℕ)
    (limit : ∀ x y, 0 < f x y → linked p q j T F x y ∧ f x y ≤ K) :
    (∑ x ∈ T, ∑ y ∈ T, f x y) ≤ 4*K*T.card := by
  let fee (x y) := if y ∈ neighbors p q j T F x then K else 0
  have one (x y) : f x y ≤ fee x y + fee y x := by
    rcases Nat.eq_zero_or_pos (f x y) with e|pos
    · rw [e]; exact Nat.zero_le _
    obtain ⟨hit,le⟩ := limit x y pos
    refine le.trans ?_
    unfold fee
    rcases hit with xy|yx
    · rw [if_pos xy]
      exact Nat.le_add_right ..
    rw [if_pos yx]
    exact Nat.le_add_left ..
  have total : (∑ x ∈ T, ∑ y ∈ T, fee x y) ≤ 2*K*T.card := by
    have row (x) (_ : x ∈ T) : (∑ y ∈ T, fee x y) ≤ 2*K := by
      rw [show (∑ y ∈ T, fee x y) =
        (T.filter fun y => y ∈ neighbors p q j T F x).card * K by
          rw [← smul_eq_mul,← sum_const,sum_filter]]
      exact Nat.mul_le_mul_right _ ((card_le_card (show
        (T.filter fun y => y ∈ neighbors p q j T F x) ⊆ neighbors p q j T F x from
          fun _ hy => (mem_filter.mp hy).2)).trans (two r big h good x))
    exact (sum_le_sum row).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])
  refine (sum_le_sum (fun x _ => sum_le_sum (fun y _ => one x y))).trans ?_
  simp only [sum_add_distrib]
  have equal : ∑ x ∈ T, ∑ y ∈ T, fee y x = ∑ x ∈ T, ∑ y ∈ T, fee x y := sum_comm
  rw [equal]
  exact (Nat.add_le_add total total).trans_eq (by ring)

theorem cost (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (K : ℕ) :
    (∑ x ∈ T, ∑ y ∈ T, paid p q j T F K x y) ≤ 4*K*T.card := by
  apply limited r big h good K
  intro x y pos
  unfold paid at pos ⊢
  split
  · rename_i hit
    have cap := (card_le_card (both r big h.family.mixed good x y)).trans hit.2
    exact ⟨hit.1,by unfold tally; omega⟩
  rename_i no
  rw [if_neg no] at pos
  omega

theorem budget (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (K : ℕ) :
    bill p q j T F ≤ due p q j T F K + 4*K*T.card := by
  rw [account p q j T F K]
  exact Nat.add_le_add_left (cost r big h good K) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCapacity
