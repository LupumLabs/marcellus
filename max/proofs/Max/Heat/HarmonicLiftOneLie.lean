import Max.Heat.HarmonicLiftAdaptive
import Max.Heat.TreeLies

/-!
# Exact adaptive identification with one hidden error

At overhead e+1, guess e digits and check the entire prefix once. Acceptance
leaves overhead e for the remaining digits. Rejection uses up the only lie,
so all digits of this stage can be read afresh without checks.
-/

namespace Max.HarmonicLiftOneLie

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftExterior
open HarmonicLiftRobust TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n e m : ℕ} {w : Word → ℕ} {p : Word}

theorem finished (start : ∀ x, 0 < w x → x ∈ extensions p 0) : Done w := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := start x hx
  obtain ⟨v, hv, rfl⟩ := start y hy
  simp [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hv]

theorem clean (sel : Selects ask n) (len : p.length + m = n)
    (cap : ∀ x, w x ≤ 1) (start : ∀ x, 0 < w x → x ∈ extensions p m) :
    Wins ask m 0 w := by
  rw [← Nat.zero_add m]
  apply guess sel len le_rfl cap start
  intro p' _ v _ all
  rw [Nat.sub_self] at all
  exact finished all

theorem decreasing (sel : Selects ask n) (len : p.length + m = n)
    (room : m ≤ capacity e) (cap : ∀ x, w x ≤ 2)
    (start : ∀ x, 0 < w x → x ∈ extensions p m) : Wins ask (m+e) 0 w := by
  induction e generalizing p m w with
  | zero =>
    have zero : m = 0 := Nat.eq_zero_of_le_zero room
    subst m
    exact done (finished start)
  | succ e ih =>
    let d := min m e
    have dm : d ≤ m := min_le_left _ _
    have de : d ≤ e := min_le_right _ _
    have left : m - d ≤ capacity e := by
      rw [capacity] at room
      unfold d
      omega
    have current (x : Word) (hx : 0 < w x) : x.length = n := by
      obtain ⟨u, hu, rfl⟩ := start x hx
      simp [hu, len]
    rw [show m+(e+1) = (m-d+e)+1+d by omega]
    apply guess (t := 1) sel len dm cap (fun x hx => start x (by omega))
    intro p' hp v sub all
    have size : p'.length + (m-d) = n := by omega
    obtain ⟨q, test⟩ := sel p' (by omega)
    apply confirm (t := 1) q (fun x => (sub x).trans (cap x)) _ le_rfl
    · intro z zv pos
      refine ih size left (fun x => (zv x).trans ((sub x).trans (cap x))) ?_
      intro x hx
      have lx := current x ((hx.trans_le (zv x)).trans_le (sub x))
      exact (prefix_iff (lx.trans size.symm)).mp ((test x lx).mp (pos x hx))
    · intro z zv smaller
      exact (clean sel len smaller fun x hx =>
        start x ((hx.trans_le (zv x)).trans_le (sub x))).pad (by omega)
    intro x no
    by_contra! large
    have lx := current x (((Nat.zero_le 1).trans_lt large).trans_le (sub x))
    exact no ((test x lx).mpr ((prefix_iff (lx.trans size.symm)).mpr (all x large)))

/-- At length zero the truncated overhead formula holds for every budget. -/
theorem exact_budget (model : Represented ask n) (sel : Selects ask n) (k u : ℕ) :
    Sequential ask {w | w.length = n} k u 1 ↔ 2*n ≤ (k-u-n)*(k-u-n-1) := by
  rw [← twice_capacity]
  by_cases zero : n = 0
  · subst n
    refine iff_of_true (done ?_) (Nat.zero_le _)
    apply finished (p := [])
    intro x hx
    rw [extensions_nil]
    by_contra h
    rw [initial, if_neg h] at hx
    exact (Nat.lt_irrefl _ hx)
  constructor
  · intro win
    rw [← extensions_nil] at win
    have tree := HarmonicLiftBatches.tree [] n (ask := ask) (by simpa using model)
    have bound := (TreeLies.necessary tree (Nat.pos_of_ne_zero zero) (by decide) win).2
    omega
  intro room
  have enough : n + u ≤ k := by
    by_contra! small
    rw [show k-u-n = 0 by omega, capacity] at room
    omega
  let s := {w : Word | w.length = n}
  have cap (x) : initial s 1 x ≤ 2 := by unfold initial; split <;> omega
  have start (x) (hx : 0 < initial s 1 x) : x ∈ extensions [] n := by
    rw [extensions_nil]
    by_contra h
    exact (show initial s 1 x = 0 from if_neg h).not_gt hx
  have win := decreasing (e := k-u-n) sel (p := []) (by simp) (by omega) cap start
  rw [show n + (k-u-n) = k-u by omega] at win
  simpa only [Sequential, s, Nat.sub_add_cancel (show u ≤ k by omega)] using win.retry u

theorem mixed_drives (n k u : ℕ) :
    Sequential mixed {w | w.length = n} k u 1 ↔ 2*n ≤ (k-u-n)*(k-u-n-1) :=
  exact_budget (fun ⟨a, b, c⟩ => .inl ⟨a, b, c, fun _ _ => Iff.rfl⟩) (mixed_selects n) k u

theorem free_ports (n k u : ℕ) :
    Sequential Lift {w | w.length = n} k u 1 ↔ 2*n ≤ (k-u-n)*(k-u-n-1) :=
  exact_budget (divider_drive n) (divider_selects n) k u

theorem bounded_ports (n k u : ℕ) :
    Sequential (bounded n) {w | w.length = n} k u 1 ↔ 2*n ≤ (k-u-n)*(k-u-n-1) :=
  exact_budget (fun d => divider_drive n d.val) (bounded_selects n) k u

/-- At 100 digits the fifteenth extra experiment is necessary and sufficient. -/
theorem hundred_digits (k u : ℕ) :
    Sequential (bounded 100) {w | w.length = 100} k u 1 ↔ 115 + u ≤ k := by
  rw [bounded_ports]
  constructor
  · intro h
    by_contra! small
    have := Nat.mul_le_mul (show k-u-100 ≤ 14 by omega) (show k-u-100-1 ≤ 13 by omega)
    omega
  intro h
  exact le_trans (by decide : 2*100 ≤ 15*14)
    (Nat.mul_le_mul (by omega) (by omega))

end Max.HarmonicLiftOneLie
