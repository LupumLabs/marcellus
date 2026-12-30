import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDescent

/-! # A shorter two-base interpolation grid

With one additive variable a square of side 2H²L⁴ suffices for the same
row parameters K and L. This pays for bases of bit height up to H²L²
without enlarging the determinant or the valuation threshold.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPair

open SixMatrix SixPrimitive SixSchedule

set_option autoImplicit false
noncomputable section

variable {p s n H A d : ℕ}

def side (n H : ℕ) := 2 * H ^ 2 * L n ^ 4

def width (n H : ℕ) := 3 * side n H + L n

def cap (n H : ℕ) := H ^ 2 * L n ^ 2

theorem positive (hn : 16 ≤ n) (hh : 0 < H) : 0 < side n H := by
  have := Lpos hn
  unfold side
  positivity

theorem le (hn : 16 ≤ n) (hh : 0 < H) : width n H ≤ R n H := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (by decide)))
    (Nat.pow_le_pow_right (Lpos hn) (by decide))

theorem cost (hh : 0 < H) : cap n H * width n H * L n ≤ 7 * K n H := by
  have h : L n ≤ H ^ 2 * L n ^ 4 := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hh))
  have w : width n H ≤ 7 * H ^ 2 * L n ^ 4 := by
    unfold width side
    linarith only [h]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)).trans_eq ?_
  unfold K cap
  ring

theorem square (hn : 16 ≤ n) (hh : 0 < H) : D n H < side n H * side n H := by
  have := Lpos hn
  refine (SixSizes.degree n H).trans_lt ?_
  rw [show side n H * side n H = H ^ 4 * L n ^ 8 * 4 by unfold side; ring]
  exact lt_mul_of_one_lt_right (by positivity) (by decide)

theorem budget (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n) (cap' : A ≤ cap n H) :
    SixCompare.Budget 1 (K n H) (L n) (width n H) n A (V n H) (44 * n) (7 * K n H) := by
  have b := SixSchedule.budget (d := 1) (by decide) hn hh size
  exact ⟨b.dim, b.pos, b.le, (Nat.mul_le_mul_left _ (le hn hh)).trans b.bits,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap')).trans (cost hh), b.volume, b.strict⟩

variable [Fact p.Prime]

theorem small {γ : Roots d} {c : Keys d} (hs : 0 < s) (dim : d ≤ 1) (hn : 16 ≤ n)
    (hh : 0 < H) (cap' : A ≤ cap n H) (h : Data p s n A γ c)
    (key : ∀ i, (c i).natAbs ≤ side n H) : SixStep.Low p s n H γ c := by
  have v := SixRational.low (p := p) (SixRational.positive h.pos c) h.nontrivial
    (SixRational.bound h.height key)
  refine v.trans_le (Nat.cast_le.mpr ?_)
  have h' : A * side n H ≤ 7 * K n H := by
    have t : side n H ≤ width n H := by unfold width; omega
    exact (Nat.mul_le_mul cap' t).trans
      ((Nat.le_mul_of_pos_right _ (Lpos hn)).trans (cost hh))
  refine (Nat.mul_le_mul h' (show d + 1 ≤ 2 by omega)).trans ?_
  apply le_trans _ (Nat.le_mul_of_pos_left _ hs)
  unfold V
  linarith only [Nat.mul_le_mul_right (K n H) (show 14 ≤ 256 * n by omega)]

theorem scalar {γ : Roots 0} {c : Keys 0} (hs : 0 < s) (even : p = 2 → 2 ≤ s)
    (hn : 16 ≤ n) (hh : 0 < H) (cap' : A ≤ cap n H) (h : Data p s n A γ c) :
    padicValRat p (form γ c - 1) < ((s * V n H + n : ℕ) : ℤ) := by
  obtain ⟨β, b, h', prim, _, loss⟩ := normalize hs even h
  have key (i) : (b i).natAbs ≤ side n H := by
    have t : (b i).natAbs = 1 := by
      apply prim
      intro j
      rw [Int.natCast_dvd, show j = i by omega]
    rw [t]
    exact positive hn hh
  have v := small hs (by decide) hn hh cap' h' key
  unfold SixStep.Low at v
  omega

theorem bound (hs : 0 < s) (even : p = 2 → 2 ≤ s) (hn : 16 ≤ n) (hh : 0 < H)
    (size : H ≤ 2 ^ n) (cap' : A ≤ cap n H) : SixDescent.Target 1 p s n A H := by
  intro γ c h
  obtain ⟨β, b, h', prim, pivot, loss⟩ := normalize hs even h
  by_cases eq : β 1 = 1
  · obtain ⟨δ, a, hd, le⟩ := SixPeel.drop h' le_rfl eq
    have t := scalar hs even hn hh cap' hd
    omega
  have low : SixStep.Low p s n H β b := by
    by_cases large : side n H ≤ OneGrid.norm (b 0, b 1)
    · have m := SixTwo.minor h'.pos eq (SixPrimitive.pair prim) large (square hn hh)
      exact SixCompare.valuation hs h'.key h'.height h'.units h'.nontrivial pivot
        (budget hn hh size cap') m
    apply small hs le_rfl hn hh cap' h'
    intro i
    have t := le_of_not_ge large
    fin_cases i
    · exact (le_max_left _ _).trans t
    exact (le_max_right _ _).trans t
  unfold SixStep.Low at low
  omega

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPair
