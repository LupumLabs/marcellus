import Max.Heat.HarmonicLiftBacktrack
import Max.Heat.TreeBacktrackPrice
import Max.Heat.TreeBacktrackRounded

/-! # Uniform bounds for arbitrary positive lie and word counts

The upper and lower bounds have the same square-root coefficient.
The additive gap is bounded independently of the word length. -/

namespace Max.HarmonicLiftLieBounds

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRobust
open HarmonicLiftExterior TreeLies

set_option autoImplicit false

noncomputable section

variable {Q : Type*} {ask : Q → Word → Prop} {n k u t : ℕ}

def upper (n t : ℕ) : ℕ := n + ⌈coefficient t * Real.sqrt n⌉₊ + 8*t

def lower (n t : ℕ) : ℕ := n + ⌈coefficient t * Real.sqrt n + correction t⌉₊

/-- Current-credit stopping removes the separate t-question surcharge. -/
theorem radical (sel : Selects ask n) (np : 0 < n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (n + ⌈coefficient t * Real.sqrt n⌉₊ + 7*t + u) u t := by
  have win := HarmonicLiftBacktrack.adaptive_pos sel Backtrack.budget np tp 0
  have := Backtrack.price_bound n t
  exact (Wins.pad win (m := n + ⌈coefficient t * Real.sqrt n⌉₊ + 7*t) (by omega)).retry u

/-- One global width rule realizes the minimum over all positive widths. -/
theorem rounded (sel : Selects ask n) (np : 0 < n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (n + 2*t + Rounded.envelope n t - 2 + u) u t := by
  simpa [Rounded.budget, Rounded.price, tp.ne', Nat.sub_sub] using
    HarmonicLiftBacktrack.adaptive_pos sel Rounded.budget np tp u

theorem sufficient (sel : Selects ask n) (np : 0 < n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (upper n t + u) u t := by
  have win := radical sel np tp 0
  exact (Wins.pad win (m := upper n t) (by unfold upper; omega)).retry u

/-- A competing bound for dense lies. Its leading cost at fixed d
is affine in both the height and the lie allowance. -/
theorem fixed_width (sel : Selects ask n) {d : ℕ} (dp : 0 < d) (t u : ℕ) :
    Sequential ask {x | x.length = n} (n + (n+d-1)/d + (d+3)*t + u) u t := by
  have win := HarmonicLiftBacktrack.sufficient sel (fixedBudget d dp) t u
  simp only [fixedBudget] at win
  rwa [show n+(n+d-1)/d+(d+2)*t+t+u = n+(n+d-1)/d+(d+3)*t+u by ring] at win

theorem necessary (model : Represented ask n) (np : 0 < n) (tp : 0 < t)
    (win : Sequential ask {x | x.length = n} k u t) : lower n t + u ≤ k := by
  rw [← extensions_nil] at win
  have tree := HarmonicLiftBatches.tree [] n (ask := ask) (by simpa using model)
  have enough := (TreeLies.necessary tree np tp win).1
  obtain _ | t := t
  · omega
  have bound := overhead_lower tree np win
  have cost : ⌈coefficient (t+1) * Real.sqrt n + correction (t+1)⌉₊ ≤ k-(n+u) := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub enough, Nat.cast_add]
    linarith
  unfold lower
  omega

/-- Linear excess uniformly in the lie budget. Keeping the same ceiling
on both sides avoids a separate rounding allowance. -/
theorem gap (n t : ℕ) : upper n t ≤ lower n t + 9*t := by
  have room : ⌈coefficient t * Real.sqrt n⌉₊ ≤
      ⌈coefficient t * Real.sqrt n + correction t⌉₊ + t := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add]
    have lo := Nat.le_ceil (coefficient t * Real.sqrt n + correction t)
    unfold correction at *
    linarith [sq_nonneg (coefficient t)]
  unfold upper lower
  omega

theorem radical_gap (n t : ℕ) :
    n + ⌈coefficient t * Real.sqrt n⌉₊ + 7*t ≤ lower n t + 8*t := by
  have := gap n t
  unfold upper at this
  omega

/-- The coefficient approaches twice the square root of the allowance.
The logarithmic term records the loss from replacing it at finite t. -/
theorem coefficient_error (t : ℕ) :
    0 ≤ 2 * Real.sqrt t - coefficient t ∧
    (2 * Real.sqrt t - coefficient t) * Real.sqrt t ≤ 1 + Real.log t := by
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
  have g : 0 ≤ coefficient t := by
    cases t with
    | zero => exact le_rfl
    | succ t => exact (coefficient_pos t).le
  have diff : 0 ≤ 2 * Real.sqrt t - coefficient t := by
    nlinarith [Real.sqrt_nonneg (t : ℝ), (coefficient_sq t).2]
  have low := correction_log t
  unfold correction at low
  exact ⟨diff, by nlinarith [mul_nonneg diff g]⟩

def Bounds (ask : Q → Word → Prop) (n t u : ℕ) : Prop :=
  (∀ k, Sequential ask {x | x.length = n} k u t → lower n t + u ≤ k) ∧
    Sequential ask {x | x.length = n} (upper n t + u) u t

theorem mixed_drives (np : 0 < n) (tp : 0 < t) (u : ℕ) : Bounds mixed n t u :=
  ⟨fun _ => necessary (fun ⟨a,b,c⟩ => .inl ⟨a,b,c, fun _ _ => Iff.rfl⟩) np tp,
    sufficient (mixed_selects n) np tp u⟩

theorem free_ports (np : 0 < n) (tp : 0 < t) (u : ℕ) : Bounds Lift n t u :=
  ⟨fun _ => necessary (divider_drive n) np tp, sufficient (divider_selects n) np tp u⟩

theorem bounded_ports (np : 0 < n) (tp : 0 < t) (u : ℕ) : Bounds (bounded n) n t u :=
  ⟨fun _ => necessary (fun d => divider_drive n d.val) np tp, sufficient (bounded_selects n) np tp u⟩

end
end Max.HarmonicLiftLieBounds
