import Max.Heat.BacktrackRootCapture
import Max.Heat.HarmonicLiftThreshold
import Max.Heat.HarmonicLiftSmallGames

/-! # When the captured root budget is minimax

The returned price is sufficient on every input. In the dense region
even an unrestricted prefix policy must pay it. -/

namespace Max.BacktrackRootCapture

open Aeneas Aeneas.Std Result MaxBacktrackSource.backtrack
open TreeLies AdaptiveProbes HarmonicLiftBatches HarmonicLiftRoot HarmonicLiftDensity
open HarmonicLiftOutsideShift (shift)

set_option autoImplicit false

variable {digits lies w : U32} {k : U64}

theorem optimal (large : 3 ≤ digits.val)
    (dense : digits.val ≤ lies.val + shift digits.val + 3)
    (run : plan_backtrack_root digits lies = ok (k,w)) :
    k.val = cost digits.val lies.val := by
  apply le_antisymm
  · obtain ⟨k',w',exec,kv,-⟩ := plan_backtrack_root_spec digits lies
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
    rw [HarmonicLiftOutsideShift.price large dense, kv, price]
    split
    · next edge =>
      have zero : lies.val = 0 := by omega
      simp [HarmonicLiftBacktrack.fixedCost, zero]
      omega
    next pos =>
      have best := (Rounded.minimum (digits.val-1) (by omega : 0 < lies.val)
        (by decide : 0 < 1)).1
      simp [Rounded.cost] at best
      omega
  exact cost_le.mpr (sufficient (prefix_selects _) run 0)

theorem exact_budget {Q : Type*} {ask : Q → Word → Prop}
    (model : Represented ask digits.val) (sel : Selects ask digits.val)
    (large : 3 ≤ digits.val) (dense : digits.val ≤ lies.val + shift digits.val + 3)
    (run : plan_backtrack_root digits lies = ok (k,w)) (m u : ℕ) :
    Sequential ask {x | x.length = digits.val} m u lies.val ↔ k.val + u ≤ m := by
  rw [budget model sel, if_neg (by omega), optimal large dense run]

/-- A restart into a rolling strategy can beat the captured budget. -/
theorem eight_three (run : plan_backtrack_root 8#u32 3#u32 = ok (k,w)) :
    k.val = cost 8 3 + 1 := by
  obtain ⟨k',w',exec,kv,-⟩ := plan_backtrack_root_spec 8#u32 3#u32
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (exec.symm.trans run))
  have sharp (m : ℕ) := HarmonicLiftRoot.eight_three (prefix_represented 8)
    (prefix_selects 8) (k := m) (u := 0)
  have eq : cost 8 3 = 21 := le_antisymm (cost_le.mpr ((sharp _).mpr le_rfl))
    ((sharp _).mp (attained 8 3))
  rw [kv, eq]
  decide +kernel

end Max.BacktrackRootCapture
