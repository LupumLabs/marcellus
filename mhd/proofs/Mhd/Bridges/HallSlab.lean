import Mhd.Generated.HallSlab
import Mhd.Hall.InterfaceLocality

/-! Scalar slots of the folded periodic normal cycle. -/

namespace Mhd.HallSlab

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallSlab

def block (n i : ℕ) : ℕ :=
  if i ≤ n - 1 - i then 2 * i else 2 * (n - 1 - i) + 1

theorem block_lt {n i : ℕ} (hi : i < n) : block n i < n := by
  unfold block
  split <;> omega

/-- The two arms occupy the even and odd positions, respectively. -/
theorem permutation (n : ℕ) :
    Function.Bijective (fun i : Fin n ↦ (⟨block n i.val, block_lt i.isLt⟩ : Fin n)) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  have he := congrArg Fin.val h
  change block n i.val = block n j.val at he
  apply Fin.ext
  unfold block at he
  split at he <;> split at he <;> omega

theorem cyclic_step {n i j : ℕ} (hi : i < n) (hj : j < n)
    (step : j = i + 1 ∨ i + 1 = n ∧ j = 0) :
    block n j ≤ block n i + 2 ∧ block n i ≤ block n j + 2 := by
  unfold block
  split <;> split <;> omega

/-- Exact for every machine input, including rejection before any slot arithmetic. -/
theorem folded_slot_spec (n i c : Usize) :
    if i.val < n.val ∧ c.val < 3 ∧ 3 * n.val ≤ Usize.max then
      ∃ s, folded_slot n i c = ok (some s) ∧
        s.val = 3 * block n.val i.val + c.val ∧ s.val < 3 * n.val
    else folded_slot n i c = ok none := by
  obtain ⟨limit, hd, vd⟩ := spec_imp_exists
    (Usize.div_spec core.num.Usize.MAX (y := 3#usize) (by decide))
  change limit.val = core.num.Usize.MAX.val / 3 at vd
  rw [core.num.Usize.MAX, UScalar.ofNatCore_val_eq] at vd
  by_cases hi : i ≥ n
  · have : n.val ≤ i.val := hi
    rw [if_neg (by omega)]
    simp [folded_slot, hi]
  have inside : i.val < n.val := lt_of_not_ge hi
  by_cases hc : c ≥ 3#usize
  · have : 3 ≤ c.val := hc
    rw [if_neg (by omega)]
    simp [folded_slot, hi, hc]
  have axis : c.val < 3 := lt_of_not_ge hc
  by_cases hn : n > limit
  · have : limit.val < n.val := hn
    rw [if_neg (by omega)]
    simp [folded_slot, hi, hc, hd, this]
  have fits : n.val ≤ limit.val := le_of_not_gt hn
  rw [if_pos (by omega)]
  obtain ⟨last, hl, vl, _⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize)
    (by change 1 ≤ n.val; omega))
  change last.val = n.val - 1 at vl
  obtain ⟨back, hb, vb, _⟩ := spec_imp_exists (Usize.sub_spec (x := last) (y := i) (by omega))
  have pos : ∃ b : Usize, (if i ≤ back then 2#usize * i else do
      let t ← 2#usize * back
      t + 1#usize) = ok b ∧ b.val = block n.val i.val := by
    unfold block
    rw [← vl, ← vb]
    by_cases h : i ≤ back
    · have le : i.val ≤ back.val := h
      rw [if_pos h, if_pos le]
      exact spec_imp_exists (Usize.mul_spec (by change 2 * i.val ≤ Usize.max; omega))
    · have lt : ¬ i.val ≤ back.val := h
      rw [if_neg h, if_neg lt]
      obtain ⟨t, ht, vt⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := back)
        (by change 2 * back.val ≤ Usize.max; omega))
      change t.val = 2 * back.val at vt
      obtain ⟨b, h', v'⟩ := spec_imp_exists (Usize.add_spec (x := t) (y := 1#usize)
        (by change t.val + 1 ≤ Usize.max; omega))
      exact ⟨b, by simp [ht, h'], by rw [v', vt]; rfl⟩
  obtain ⟨b, hpos, vpos⟩ := pos
  have small := block_lt inside
  obtain ⟨base, hm, vm⟩ := spec_imp_exists (Usize.mul_spec (x := 3#usize) (y := b)
    (by change 3 * b.val ≤ Usize.max; omega))
  change base.val = 3 * b.val at vm
  obtain ⟨s, hs, vs⟩ := spec_imp_exists (Usize.add_spec (x := base) (y := c) (by omega))
  refine ⟨s, ?_, by omega, by omega⟩
  simp only [folded_slot, if_neg hi, if_neg hc, hd, bind_tc_ok, if_neg hn, hl, hb, hpos, hm, hs]

open HallMidpoint NativeHallGuide HallAdjoint

/-- If a physical output changes, some changed input lies in the folded band.
This is a statement about normal slots. Decoupling tangential modes separately
requires a layered coefficient. -/
theorem guide_band {Site : Type*} (grid : Grid Site) (k : Site → ℝ) (g : Triple) (h : ℝ)
    (n : Usize) (coord : Site → Usize)
    (fits : 3 * n.val ≤ Usize.max) (inside : ∀ p, (coord p).val < n.val)
    (hx : ∀ p, (coord (grid.wraps.x p)).val = (coord p).val + 1 ∨
      (coord p).val + 1 = n.val ∧ (coord (grid.wraps.x p)).val = 0)
    (hy : ∀ p, coord (grid.wraps.y p) = coord p)
    (hz : ∀ p, coord (grid.wraps.z p) = coord p)
    {q : Site} {u v : Density Site}
    (changed : guidePreconditioner grid k g h u q ≠ guidePreconditioner grid k g h v q) :
    ∃ p, u p ≠ v p ∧ ∀ a b : Usize, a.val < 3 → b.val < 3 →
      ∃ row col, folded_slot n (coord q) a = ok (some row) ∧
        folded_slot n (coord p) b = ok (some col) ∧
        row.val ≤ col.val + HALF_BANDWIDTH.val ∧ col.val ≤ row.val + HALF_BANDWIDTH.val := by
  let layer := fun p ↦ block n.val (coord p).val
  have near : ∃ p, layer p ≤ layer q + 4 ∧ layer q ≤ layer p + 4 ∧ u p ≠ v p := by
    by_contra! hf
    exact changed (guidePreconditioner_local grid k g h layer
      (fun p ↦ cyclic_step (inside p) (inside _) (hx p))
      (fun p ↦ by simp only [layer, hy]) (fun p ↦ by simp only [layer, hz]) q hf)
  obtain ⟨p, h₁, h₂, hp⟩ := near
  refine ⟨p, hp, ?_⟩
  intro a b ha hb
  obtain ⟨row, hr, vr, _⟩ := (if_pos ⟨inside q, ha, fits⟩).mp (folded_slot_spec n (coord q) a)
  obtain ⟨col, hc, vc, _⟩ := (if_pos ⟨inside p, hb, fits⟩).mp (folded_slot_spec n (coord p) b)
  refine ⟨row, col, hr, hc, ?_⟩
  unfold HALF_BANDWIDTH
  change row.val ≤ col.val + 14 ∧ col.val ≤ row.val + 14
  unfold layer at h₁ h₂
  omega

end Mhd.HallSlab
