import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClaim
import Max.Hypotheses.PolyMax.SignSpread.DeleteStart

/-! # A common smaller array on the original maximizing sample

The selected old positions may depend on the deletion. Each selected
point must be assigned a different regular equilibrium of the same
target array. The target may be neutral, inactive, or have coincident
sites. It must keep at least one label. A protected assignment also
requires strict closest ownership among all original equilibria.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneInjection

open Challenge SignSpread Electrostatics Filter RayPruneRecord JointWeakDeleteClaim

set_option autoImplicit false
noncomputable section

variable {n m d r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {S T : Finset Space} {α : ℝ}

def Sends (T : Finset Space) (P : Fin m → Space) (Q : Fin m → ℝ) :=
  ∃ y : T → Space, Function.Injective y ∧ ∀ i, Nondegenerate P Q (y i)

def Saves (S : Finset Space) (n r : ℕ) (α : ℝ) :=
  ∃ T ⊆ S, α*S.card ≤ (T.card:ℝ) ∧ ∃ m : ℕ, 0 < m ∧ m+r ≤ n ∧
    ∃ (P : Fin m → Space) (Q : Fin m → ℝ), Sends T P Q

theorem count (hm : 0 < m) (a : Sends T P Q) : T.card ≤ maxCount m := by
  obtain ⟨_,inj,live⟩ := a
  simpa using JointWeakDeleteCount.regular_bound hm inj live

theorem cap (a : Record n d) (hm : 0 < m) (mn : m < n) (save : r ≤ n-m)
    (sent : Sends T P Q) : 2^(r/d)*T.card < maxCount n :=
  (Nat.mul_le_mul_left _ (count hm sent)).trans_lt (RayPruneRecord.cap a mn save)

theorem census (a : Saves S n r α) (full : S.card = maxCount n) :
    ∃ m : ℕ, m+r ≤ n ∧ α*maxCount n ≤ (maxCount m:ℝ) := by
  obtain ⟨_,_,high,m,hm,small,_,_,sent⟩ := a
  rw [full] at high
  exact ⟨m,small,high.trans (Nat.cast_le.mpr (count hm sent))⟩

theorem obstruction (a : Record n d) (rp : 0 < r) (full : S.card = maxCount n)
    (save : Saves S n r α) : (2:ℝ)^(r/d)*α < 1 := by
  obtain ⟨m,small,high⟩ := census save full
  exact RayPruneRate.obstruction (r := r) a (by omega) (by omega) high

theorem enough (keep : ∀ d : ℕ, 0 < d → ∃ α : ℝ, 0 < α ∧ ∃ r : ℕ → ℕ,
    Tendsto r atTop atTop ∧ ∀ᶠ n in atTop, Record n d →
      ∃ S : Finset Space, S.card = maxCount n ∧ Saves S n (r n) α) : Rate.Subexp := by
  apply RayPruneRate.recurrence
  intro d hd
  obtain ⟨b,pos,s,up,ev⟩ := keep d hd
  refine ⟨b,pos,s,up,ev.mono ?_⟩
  intro n step a
  obtain ⟨_,full,ok⟩ := step a
  exact census ok full

theorem original (ap : 0 < α) {r : ℕ → ℕ} (up : Tendsto r atTop atTop)
    (keep : ∀ᶠ n in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space),
      Prepared.Data p q → DeleteStart.Full p q → S.card = maxCount n →
      (∀ x ∈ S, Nondegenerate p q x) → Saves S n (r n) α) : Rate.Subexp := by
  apply enough
  intro d hd
  refine ⟨α,ap,r,up,?_⟩
  filter_upwards [keep,eventually_ge_atTop 4] with n yes hn
  obtain ⟨p,q,S,data,full,size,reg⟩ := DeleteStart.realize hn
  exact fun _ => ⟨S,size,yes p q S data full size reg⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneInjection
