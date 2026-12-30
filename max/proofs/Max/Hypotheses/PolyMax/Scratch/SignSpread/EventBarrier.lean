import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventStability
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventCount

/-! # A physical bound for singular positions at precision L

Each offsite singular position is isolated to twice a chosen radius.
On its own sphere at least one of the four normalized physical defects
must exceed 2⁻ᴸ. With those hypotheses, one real strength line has at
most 31 n (752000 (L+1))³ such positions. The cost of passing from
physical to polynomial tests is 28 bits, independent of the array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBarrier

open EventModel EventZeros EventSize EventTrial EventCount EventStability

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x y : Space} {r : ℝ}

def tol (L : ℕ) := ((2:ℝ)^L)⁻¹

def Resolved (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (x : Space) :=
  ∃ r, Ball p q i x r ∧
    ∀ y, dist x y = r → ¬ Small p q i y (exactInput p y) (tol L)

theorem away (b : Ball p q i x r) (d : dist x y ≤ r) : ∀ j, y ≠ p j := by
  rintro j rfl
  linarith [b.small j,b.pos]

theorem budget (L : ℕ) : Budget (7*((2:ℝ)^(L+28))⁻¹) (tol L/16) := by
  have lo : 0 < ((2:ℝ)^L)⁻¹ := by positivity
  have hi : ((2:ℝ)^L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  unfold tol
  rw [pow_add,mul_inv_rev]
  refine ⟨by positivity,by positivity,?_,?_⟩ <;> norm_num <;> linarith

theorem certify (live : q i ≠ 0) (h : Resolved p q i L x) :
    Robust p q i (L+28) (tol L/16) x := by
  obtain ⟨r,b,wall⟩ := h
  refine ⟨r,b,fun _ near => hit (budget L) live b.zero near,?_⟩
  intro y eq w near
  apply le_of_not_gt
  intro pass
  have low := contain (budget L) live (away b eq.le) near pass
  rw [show 16 * (tol L / 16) = tol L by ring] at low
  exact wall y eq low

def factor : ℕ := 31 * 752000^3

theorem count (live : q i ≠ 0) (T : Finset Space) (good : ∀ x ∈ T, Resolved p q i L x) :
    T.card ≤ factor*n*(L+1)^3 := by
  have le := EventCount.count T (fun x hx => certify live (good x hx))
  have d : cost (L+28) ≤ 752000*(L+1) := by unfold cost; omega
  refine le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 3)).trans_eq ?_)
  unfold factor
  ring

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBarrier
