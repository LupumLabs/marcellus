import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelInteger

/-! # One orientation, one target and integral data suffice

Any prescribed coefficient bound h(n) on excluded relations is allowed.
The smaller orientation class may be chosen separately on every array.
No height bound or assumption on the number of sites is needed beyond
positive n sufficiently large for the rate being tested.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRate

open LevelBalance LevelInteger LevelRecord Challenge Filter
set_option autoImplicit false
noncomputable section

variable {c : Space} {d : ℕ}

theorem absorb (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2 * 2^(n/(2*d)) + n ≤ 2^(n/d) := by
  filter_upwards [eventually_ge_atTop ((2*d+2)*(2*d))] with n hn
  let k := n/(2*d)
  have pos : 0 < 2*d := by omega
  have large : 2*d+2 ≤ k := (Nat.le_div_iff_mul_le pos).mpr hn
  have bound : n < (k+1)*(2*d) := by
    by_contra! bad
    exact (Nat.lt_succ_self k).not_ge ((Nat.le_div_iff_mul_le pos).mpr bad)
  have fit : 2*k ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_assoc,mul_left_comm]
    exact Nat.div_mul_le_self _ _)
  have low : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have cost := Nat.mul_le_mul_right (2*d) low
  have rest := Nat.mul_le_mul_left (2^k) (show 2*d+2 ≤ 2^k from by omega)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) fit)
  rw [two_mul k,pow_add]
  change 2 * 2^k + n ≤ 2^k * 2^k
  rw [Nat.mul_add] at rest
  omega

def Minority (c : Space) (h : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop,
    ∀ {m : ℕ} {a : Fin n → Fin 3 → ℤ} {b : Fin n → ℤ} {z : Fin m → Space},
      Model c (h n) a b z →
        let v := volume (latticeSite ∘ a) (fun i => (b i : ℝ)) z
        min (pos v) (neg v) ≤ 2^(n/d)

theorem equivalent (hc : c ≠ 0) (h : ℕ → ℕ) :
    Subexp maxCount ↔ Minority c h := by
  rw [LevelRecord.equivalent hc]
  constructor
  · intro rate k hk
    filter_upwards [rate k hk,eventually_gt_atTop 0] with n bound hn
    intro m a b z data
    have mem := member data.position.injective data.position.active data.exact.toSample
    rw [Fintype.card_fin] at mem
    have size := (LevelRecord.le hn hc mem).trans bound
    have small (v : Fin m → ℝ) : pos v ≤ m := by
      simpa [pos] using Finset.card_filter_le (s := Finset.univ) (fun i => 0 < v i)
    exact le_trans (min_le_left _ _) ((small _).trans size)
  intro rate k hk
  filter_upwards [rate (2*k) (by omega),absorb hk,eventually_gt_atTop 0] with n cost limit hn
  obtain ⟨a,b,z,data⟩ := LevelInteger.attain (h n) hn hc
  have pay := minority hc data.position.injective data.position.active data.exact
  exact pay.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 (cost data)) n).trans limit)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRate
