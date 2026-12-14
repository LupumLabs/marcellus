import Max.Heat.AdaptiveProbes
import Max.Heat.HarmonicLiftRobust

/-!
# Feedback with faulty lift readings

The two-edge family needs a full additional sweep per hidden error.
With prefix tests, guess a block of digits, then confirm the whole prefix.
A rejected guess spends at least one unit of the global error budget.
-/

namespace Max.HarmonicLiftAdaptive

open HarmonicLiftBatches HarmonicLiftExterior HarmonicLiftFeedback HarmonicLiftRobust
open AdaptiveProbes
open scoped Classical

set_option autoImplicit false

theorem fixed_port (n k u t : ℕ) :
    Sequential twoEdge {w | w.length = n} k u t ↔ n = 0 ∨ 2^n * (t+1) + u ≤ k+1 := by
  have cover (x : Word) (hx : x ∈ words n) : ∃ q, twoEdge q x := by
    obtain ⟨q, test⟩ := twoEdge_singletons n x hx
    exact ⟨q, (test x hx).mpr rfl⟩
  rw [← words_eq, singleton_budget (twoEdge_unique n) cover, words_card]
  have h : 2^n ≤ 1 ↔ n = 0 := by
    cases n with
    | zero => simp
    | succ n =>
      have pos : 0 < 2^n := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  rw [h]

variable {Q : Type*} {ask : Q → Word → Prop} {w : Word → ℕ} {p : Word}
  {n m k u t b r : ℕ}

theorem prefix_iff {p x : Word} (len : x.length = p.length + m) :
    x.take p.length = p ↔ x ∈ extensions p m := by
  constructor
  · intro eq
    exact ⟨x.drop p.length, by simp [len], by rw [← eq, List.length_take_of_le (by omega),
      List.take_append_drop]⟩
  rintro ⟨y, _, rfl⟩
  exact List.take_left

/-- Probe the next d digits once each. Every candidate that still has
maximum weight follows the guessed prefix, even if other candidates do not. -/
theorem guess {d : ℕ} (sel : Selects ask n) (len : p.length + m = n) (le : d ≤ m)
    (cap : ∀ x, w x ≤ t+1) (start : ∀ x, t < w x → x ∈ extensions p m)
    (next : ∀ p' : Word, p'.length = p.length + d → ∀ v ≤ w,
      (∀ x, t < v x → x ∈ extensions p' (m-d)) → Wins ask k 0 v) :
    Wins ask (k+d) 0 w := by
  induction d generalizing m p w with
  | zero => exact next p rfl w le_rfl start
  | succ d ih =>
    obtain _ | m := m
    · omega
    obtain ⟨q, test⟩ := sel (p ++ [true]) (by simp; omega)
    apply step q
    intro a
    let c := decide a
    have sub : update ask w q a ≤ w := update_le _ _
    refine ih (p := p ++ [c]) (m := m) (by simp; omega) (by omega)
      (fun x => (sub x).trans (cap x)) ?_ ?_
    · intro x hx
      have agree : ask q x = a := by
        by_contra ne
        have := cap x
        rw [update, if_neg ne] at hx
        omega
      obtain ⟨y, hy, rfl⟩ := start x (hx.trans_le (sub x))
      obtain _ | ⟨digit, y⟩ := y
      · simp at hy
      have eq : digit = c := by
        have ht := test (p ++ digit :: y) (by simp [hy, len])
        rw [agree, show (p ++ [true]).length = (p ++ [digit]).length by simp,
          show p ++ digit :: y = p ++ [digit] ++ y by simp, List.take_left] at ht
        cases digit <;> simp at ht <;> simp [c, ht]
      exact ⟨y, by simpa using hy, by simp [eq]⟩
    intro p' hp v hv all
    apply next p' (by simp at hp; omega) v (hv.trans sub)
    rwa [Nat.succ_sub_succ_eq_sub]

private theorem blocks (sel : Selects ask n) (len : p.length + m = n)
    (room : m ≤ r*b) (cap : ∀ x, w x ≤ t+1)
    (start : ∀ x, 0 < w x → x ∈ extensions p m) :
    Wins ask ((r+t)*(b+t)) 0 w := by
  induction h : r+t using Nat.strong_induction_on generalizing p m r t w with
  | h total ih =>
    subst total
    cases r with
    | zero =>
      have zero : m = 0 := by simpa using room
      subst m
      apply done
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := start x hx
      obtain ⟨v, hv, rfl⟩ := start y hy
      simp [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hv]
    | succ r =>
      let d := min m b
      have dm : d ≤ m := min_le_left _ _
      have db : d ≤ b := min_le_right _ _
      have left : m - d ≤ r*b := by
        rw [Nat.succ_mul] at room
        unfold d
        omega
      have current (x : Word) (hx : 0 < w x) : x.length = n := by
        obtain ⟨u, hu, rfl⟩ := start x hx
        simp [hu, len]
      have cost : (r+t)*(b+t) + t + d ≤ (r+1+t)*(b+t) := by
        rw [Nat.succ_add, Nat.succ_mul]
        omega
      apply Wins.pad _ cost
      apply guess sel len dm cap (fun x hx => start x (by omega))
      intro p' hp v sub all
      have size : p'.length + (m-d) = n := by omega
      obtain ⟨q, test⟩ := sel p' (by omega)
      apply confirm (t := t) q (fun x => (sub x).trans (cap x)) _ le_rfl
      · intro z zv pos
        refine ih (r+t) (by omega) size left
          (fun x => (zv x).trans ((sub x).trans (cap x))) ?_ rfl
        intro x hx
        have lx := current x ((hx.trans_le (zv x)).trans_le (sub x))
        exact (prefix_iff (lx.trans size.symm)).mp ((test x lx).mp (pos x hx))
      · intro z zv smaller
        cases t with
        | zero =>
          apply done
          intro x hx
          exact ((smaller x).not_gt hx).elim
        | succ t =>
          have win := ih (r+1+t) (by omega) len room smaller
            (fun x hx => start x ((hx.trans_le (zv x)).trans_le (sub x))) rfl
          apply win.pad
          rw [Nat.succ_add, Nat.add_succ r]
          exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      intro x no
      by_contra! large
      have lx := current x (((Nat.zero_le t).trans_lt large).trans_le (sub x))
      exact no ((test x lx).mpr ((prefix_iff (lx.trans size.symm)).mpr (all x large)))

/-- Use r blocks of at most b digits. Each failed block consumes at least one
hidden error. Erasures only require retrying the interrupted experiment. -/
theorem block_budget (sel : Selects ask n) (room : n ≤ r*b) (cost : (r+t)*(b+t)+u ≤ k) :
    Sequential ask {w | w.length = n} k u t := by
  let s := {w : Word | w.length = n}
  have cap (x) : initial s t x ≤ t+1 := by unfold initial; split <;> omega
  have start (x) (hx : 0 < initial s t x) : x ∈ extensions [] n := by
    rw [extensions_nil]
    by_contra h
    exact (show initial s t x = 0 from if_neg h).not_gt hx
  have win := blocks sel (p := []) (by simp) room cap start
  have enough : u ≤ k := by omega
  simpa only [Sequential, s, Nat.sub_add_cancel enough] using
    (win.pad (m := k-u) (by omega)).retry u

theorem mixed_drives (room : n ≤ r*b) (cost : (r+t)*(b+t)+u ≤ k) :
    Sequential mixed {w | w.length = n} k u t :=
  block_budget (mixed_selects n) room cost

theorem free_ports (room : n ≤ r*b) (cost : (r+t)*(b+t)+u ≤ k) :
    Sequential Lift {w | w.length = n} k u t :=
  block_budget (divider_selects n) room cost

theorem bounded_ports (room : n ≤ r*b) (cost : (r+t)*(b+t)+u ≤ k) :
    Sequential (bounded n) {w | w.length = n} k u t :=
  block_budget (bounded_selects n) room cost

/-- At square lengths and fixed error budget, the overhead is sublinear. -/
theorem square (r t u : ℕ) :
    Sequential (bounded (r^2)) {w | w.length = r^2} ((r+t)^2 + u) u t :=
  bounded_ports (r := r) (b := r) (by rw [sq]) (by rw [sq])

end Max.HarmonicLiftAdaptive
