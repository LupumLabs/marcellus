import Navier.LayoutCapture.Span

/-! The same mixed-radix fold packs dense cells and padded face components.
The product of the padded prefix bounds every intermediate machine integer. -/

namespace Navier.LayoutCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierLayoutCapture geometry

set_option autoImplicit false

variable {d : Usize} (c x : Axes d)

/-- Fold the first k digits in storage order. -/
def pack (width pos : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pack width pos i * width i + pos i

def radix (g i : ℕ) := digit c i + 2 * g

def position (g i : ℕ) := digit x i + g

def rank (g : ℕ) := pack (radix c g) (position x g)

theorem rank_step (g i : ℕ) : rank c x g (i+1) =
    rank c x g i * (digit c i + 2*g) + digit x i + g := by
  rw [add_assoc]
  rfl

theorem width_le {i : ℕ} (hi : i < d.val) : digit c i + 2 ≤ volume c.val := by
  apply le_trans _ (suffix_le c i)
  rw [suffix_step c hi]
  exact Nat.le_mul_of_pos_right _ (volume_pos _)

theorem prefix_le (i : ℕ) : volume (c.val.take i) ≤ volume c.val := by
  have full : volume (c.val.take i) * suffix c i = volume c.val := by
    unfold suffix volume
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  exact (Nat.le_mul_of_pos_right _ (volume_pos _)).trans_eq full

theorem prefix_step {i : ℕ} (hi : i < d.val) :
    volume (c.val.take (i+1)) = volume (c.val.take i) * (digit c i + 2) := by
  have good : i < c.val.length := by rwa [Std.Array.length_eq]
  rw [List.take_succ_eq_append_getElem good, volume, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, digit, getElem!_pos c.val i good]
  rfl

theorem rank_lt {g : ℕ} (pad : g ≤ 1) (inside : Inside c x) (i : ℕ) (hi : i ≤ d.val) :
    rank c x g i < volume (c.val.take i) := by
  induction i with
  | zero => simp [rank, pack, volume]
  | succ i ih =>
    have live : i < d.val := hi
    have below := inside i live
    rw [rank_step, prefix_step c live]
    have room := Nat.mul_le_mul_right (digit c i + 2) (Nat.succ_le_of_lt (ih live.le))
    rw [Nat.succ_mul] at room
    have le := Nat.mul_le_mul_left (rank c x g i)
      (show digit c i + 2 * g ≤ digit c i + 2 by omega)
    omega

variable {c x}

private theorem offset_loop_spec (admitted : volume c.val ≤ Usize.max) (inside : Inside c x)
    (g : Usize) (pad : g.val ≤ 1) :
    offset_loop c x g 0#usize 0#usize ⦃ a => a.val = rank c x g.val d.val ⦄ := by
  unfold offset_loop
  apply loop.spec_decr_nat
    (measure := fun s : Usize × Usize => d.val - s.2.val)
    (inv := fun s => s.2.val ≤ d.val ∧ s.1.val = rank c x g.val s.2.val)
  · rintro ⟨acc, i⟩ ⟨bound, eq⟩
    dsimp only at bound eq ⊢
    by_cases live : i.val < d.val
    · obtain ⟨n, hn, en⟩ := read c i live
      obtain ⟨v, hv, ev⟩ := read x i live
      have safe := ((rank_lt c x pad inside _ (Nat.succ_le_of_lt live)).trans_le
        (prefix_le c _)).trans_le admitted
      rw [rank_step, ← eq, ← en, ← ev] at safe
      have extent := (width_le c live).trans admitted
      rw [← en] at extent
      obtain ⟨two, times, twice⟩ := spec_imp_exists
        (Usize.mul_spec (x := 2#usize) (y := g) (by change 2 * g.val ≤ _; omega))
      change two.val = 2 * g.val at twice
      obtain ⟨w, width, ew⟩ := spec_imp_exists
        (Usize.add_spec (x := n) (y := two) (by omega))
      obtain ⟨p, product, ep⟩ := spec_imp_exists
        (Usize.mul_spec (x := acc) (y := w) (by rw [ew, twice]; omega))
      rw [ew, twice] at ep
      obtain ⟨q, plus, epa⟩ := spec_imp_exists
        (Usize.add_spec (x := p) (y := v) (by omega))
      obtain ⟨a, shift, ea⟩ := spec_imp_exists
        (Usize.add_spec (x := q) (y := g) (by omega))
      obtain ⟨j, step, ej⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at ej
      simp only [offset_loop.body, if_pos (show i < d from live), hn, times, width,
        product, hv, plus, shift, step, bind_tc_ok, spec_ok, ej]
      refine ⟨⟨live, ?_⟩, by omega⟩
      rw [ea, epa, ep, eq, ev, en, rank_step]
    · rw [show i.val = d.val by omega] at eq
      simp only [offset_loop.body, if_neg (show ¬i < d from live), spec_ok, eq]
  · exact ⟨Nat.zero_le _, rfl⟩

theorem offset_spec (admitted : volume c.val ≤ Usize.max) (inside : Inside c x)
    (padded : Bool) :
    offset c x padded ⦃ a => a.val = rank c x padded.toNat d.val ∧
      a.val < volume c.val ⦄ := by
  have small := (rank_lt c x (Bool.toNat_le padded) inside d.val le_rfl).trans_le
    (prefix_le c _)
  cases padded with
  | false =>
    obtain ⟨_, run, eq⟩ := spec_imp_exists (offset_loop_spec admitted inside 0#usize (by decide))
    simp only [offset, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, run, spec_ok]
    exact ⟨eq, eq.trans_lt small⟩
  | true =>
    obtain ⟨_, run, eq⟩ := spec_imp_exists (offset_loop_spec admitted inside 1#usize (by decide))
    simp only [offset, ↓reduceIte, bind_tc_ok, run, spec_ok]
    exact ⟨eq, eq.trans_lt small⟩

end Navier.LayoutCapture
