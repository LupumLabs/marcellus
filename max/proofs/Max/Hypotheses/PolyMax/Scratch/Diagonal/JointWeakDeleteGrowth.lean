import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # Polynomial growth from increments with proportional loss

The term A M(n) is paid from the increase of a degree-k majorant
after multiplying the recurrence by no further powers of n. For
k ≥ 2A+2 and n ≥ k this leaves at least one copy of n^k for the
additive price. All smaller sizes enter the leading coefficient.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGrowth

open Challenge Filter

set_option autoImplicit false
noncomputable section

theorem slope (n k : ℕ) (hn : 0 < n) :
    (n+k)*(n-1)^k ≤ n*n^k := by
  induction k with
  | zero => simp
  | succ k h =>
    have step : (n+(k+1))*(n-1) ≤ (n+k)*n := by
      cases n with
      | zero => omega
      | succ m => rw [Nat.succ_sub_one]; nlinarith
    calc
      _ = (n+(k+1))*(n-1)*(n-1)^k := by ring
      _ ≤ (n+k)*n*(n-1)^k := Nat.mul_le_mul_right _ step
      _ = ((n+k)*(n-1)^k)*n := by ring
      _ ≤ _ := by rw [pow_succ n,← Nat.mul_assoc]; exact Nat.mul_le_mul_right n h

theorem room {A k n : ℕ} (large : 2*A+2 ≤ k) (hn : k ≤ n) :
    n*(n-1)^k + (A+1)*n^k ≤ n*n^k := by
  have pos : 0 < n := by omega
  have scale : (A+1)*(n+k) ≤ n*k := by
    calc
      _ ≤ (A+1)*(n+n) := Nat.mul_le_mul_left _ (by omega)
      _ = n*(2*A+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ large
  apply le_of_mul_le_mul_left _ (show 0 < n+k by omega)
  calc
    _ = n*((n+k)*(n-1)^k) + ((A+1)*(n+k))*n^k := by ring
    _ ≤ n*(n*n^k) + (n*k)*n^k :=
      Nat.add_le_add (Nat.mul_le_mul_left n (slope n k pos)) (Nat.mul_le_mul_right _ scale)
    _ = _ := by ring

theorem step {A B C a k n x y : ℕ} (large : 2*A+2 ≤ k) (add : a ≤ k)
    (hn : k ≤ n) (cost : B ≤ C) (old : y ≤ C*(n-1)^k)
    (inc : n * (x-y) ≤ A*x+B*n^a) : x ≤ C*n^k := by
  have pos : 0 < n := by omega
  have prev : n*x ≤ n*y + (A*x+B*n^a) := by
    have h := Nat.mul_le_mul_left n (show x ≤ y+(x-y) by omega)
    rw [Nat.mul_add] at h
    exact h.trans (Nat.add_le_add_left inc _)
  have price : n*y + B*n^a + A*(C*n^k) ≤ n*(C*n^k) := calc
    _ ≤ n*(C*(n-1)^k) + C*n^k + A*(C*n^k) :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left n old)
        (Nat.mul_le_mul cost (Nat.pow_le_pow_right pos add))) _
    _ = C*(n*(n-1)^k+(A+1)*n^k) := by ring
    _ ≤ C*(n*n^k) := Nat.mul_le_mul_left _ (room large hn)
    _ = _ := by ring
  by_contra! gt
  have bad := Nat.mul_lt_mul_of_pos_left gt (show 0 < n-A by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at bad
  omega

theorem isolated {A B a : ℕ}
    (recurrence : ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      A * maxCount n + B * n^a) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max a (2*A+2))) := by
  obtain ⟨N,high⟩ := eventually_atTop.1 recurrence
  let k := max a (2*A+2)
  let b := max N k
  let C := max B (maxCount b)
  refine ⟨C,(bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  intro n hn
  change maxCount n ≤ C * n^k
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases small : n+1 ≤ b
    · have le : maxCount b ≤ C := le_max_right ..
      exact ((maxCount_mono hn small).trans le).trans
        (Nat.le_mul_of_pos_right C (pow_pos hn k))
    have active : b ≤ n := by omega
    have big : N ≤ n := (le_max_left ..).trans active
    have room : k ≤ n := (le_max_right ..).trans active
    refine step (le_max_right ..) (le_max_left ..) (by omega) (le_max_left ..)
      ?_ (high _ (by omega))
    rw [Nat.succ_sub_one]
    exact ih (by unfold k at room; omega)

theorem polynomial {A B a : ℕ}
    (recurrence : ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      A * maxCount n + B * n^a) : PolynomialMaxwell := by
  obtain ⟨C,bound⟩ := isolated recurrence
  exact ⟨C,max a (2*A+2),bound⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGrowth
