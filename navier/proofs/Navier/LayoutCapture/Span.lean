import Navier.LayoutCapture.Size

/-! The shape check and the strides reused by face and scalar stencils. -/

namespace Navier.LayoutCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierLayoutCapture geometry

set_option autoImplicit false

abbrev Axes (d : Usize) := Std.Array Usize d

variable {d : Usize} (c x : Axes d)

def digit (i : ℕ) := x.val[i]!.val

theorem read (i : Usize) (hi : i.val < d.val) :
    ∃ n, Std.Array.index_usize c i = ok n ∧ n.val = digit c i.val := by
  have bound : i.val < c.val.length := by rwa [Std.Array.length_eq]
  obtain ⟨n, call, rfl⟩ := spec_imp_exists (Std.Array.index_usize_spec c i bound)
  exact ⟨_, call, by rw [digit, getElem!_pos c.val i.val bound]⟩

def Inside : Prop := ∀ i < d.val, digit x i < digit c i

theorem contains_spec :
    geometry.contains c x ⦃ b => b = true ↔ Inside c x ⦄ := by
  unfold geometry.contains contains_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => d.val - i.val)
    (inv := fun i => ∀ j < i.val, digit x j < digit c j)
  · intro i before
    by_cases live : i.val < d.val
    · obtain ⟨n, hn, en⟩ := read c i live
      obtain ⟨v, hv, ev⟩ := read x i live
      obtain ⟨k, step, ek⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [contains_loop.body, show i < d from live, ↓reduceIte, hv, hn, bind_tc_ok]
      split
      next out =>
        have bad : ¬Inside c x := by
          intro all
          exact (not_lt.mpr (show n.val ≤ v.val from out)) (by rw [ev, en]; exact all _ live)
        simp [spec_ok, bad]
      next good =>
        simp only [step, bind_tc_ok, spec_ok]
        refine ⟨?_, by scalar_tac⟩
        intro j hj
        rcases lt_or_eq_of_le (show j ≤ i.val by scalar_tac) with earlier | rfl
        · exact before j earlier
        · rw [← ev, ← en]
          exact lt_of_not_ge good
    · simp only [contains_loop.body, if_neg (show ¬i < d from live), spec_ok]
      exact iff_of_true trivial (fun j hj => before j (by omega))
  · intro j hj
    scalar_tac

def suffix (i : ℕ) := volume (c.val.drop i)

theorem suffix_step {i : ℕ} (hi : i < d.val) :
    suffix c i = (digit c i + 2) * suffix c (i+1) := by
  have valid : i < c.val.length := by rwa [Std.Array.length_eq]
  rw [suffix, List.drop_eq_getElem_cons valid, volume, List.map_cons, List.prod_cons,
    digit, getElem!_pos c.val i valid]
  rfl

theorem suffix_end (i : ℕ) (stop : d.val ≤ i) : suffix c i = 1 := by
  have endAt : c.val.length ≤ i := by rwa [Std.Array.length_eq]
  simp [suffix, List.drop_eq_nil_of_le endAt, volume]

theorem suffix_le (i : ℕ) : suffix c i ≤ volume c.val := by
  have eq : volume c.val = volume (c.val.take i) * suffix c i := by
    unfold suffix volume
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  exact (Nat.le_mul_of_pos_left _ (volume_pos _)).trans_eq eq.symm

/-- Starting at zero gives the block length. Starting just past an axis gives its stride. -/
theorem span_spec (admitted : volume c.val ≤ Usize.max) (first : Usize) :
    geometry.span c first ⦃ y => y.val = suffix c first.val ⦄ := by
  unfold geometry.span span_loop
  have size := (suffix_le c first.val).trans admitted
  apply loop.spec_decr_nat
    (measure := fun s : Usize × Usize => d.val - s.1.val)
    (inv := fun s => 0 < s.2.val ∧ suffix c first.val = s.2.val * suffix c s.1.val)
  · rintro ⟨i, acc⟩ ⟨pos, eq⟩
    dsimp only at pos eq ⊢
    by_cases live : i.val < d.val
    · obtain ⟨n, hn, en⟩ := read c i live
      rw [suffix_step c live, ← en, ← mul_assoc] at eq
      have prod : acc.val * (n.val + 2) ≤ Usize.max :=
        (Nat.le_mul_of_pos_right _ (volume_pos _)).trans (eq.symm.trans_le size)
      have width := (Nat.le_mul_of_pos_left _ pos).trans prod
      obtain ⟨w, hw, ew⟩ := spec_imp_exists (Usize.add_spec (x := n) (y := 2#usize) width)
      change w.val = n.val + 2 at ew
      obtain ⟨p, hp, ep⟩ := spec_imp_exists (Usize.mul_spec (x := acc) (y := w) (by rwa [ew]))
      obtain ⟨j, hj, ej⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at ej
      simp only [span_loop.body, if_pos (show i < d from live), hn, hw, hp, hj, bind_tc_ok,
        spec_ok, ep, ew, ej]
      exact ⟨⟨Nat.mul_pos pos (by omega), eq⟩, by omega⟩
    · rw [suffix_end _ _ (not_lt.mp live), mul_one] at eq
      simp only [span_loop.body, if_neg (show ¬i < d from live), spec_ok]
      exact eq.symm
  · exact ⟨by change 0 < 1; decide, by simp⟩

end Navier.LayoutCapture
