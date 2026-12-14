import Mhd.Bridges.HallLayer.Evidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The line scan counts each layer exactly once, including aliased stencils. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallLayer

private theorem charge_spec (a x : U128) :
    ∃ r, charge a x = ok r ∧ match r with
      | none => U128.max < a.val + x.val ^ 2
      | some z => z.val = a.val + x.val ^ 2 := by
  have h := U128.checked_mul_bv_spec x x
  cases he : U128.checked_mul x x with
  | none =>
    rw [he] at h
    exact ⟨none, by simp [charge, lift, he], (show U128.max < x.val * x.val from h).trans_le
      (by rw [sq]; omega)⟩
  | some y =>
    rw [he] at h
    have hy : y.val = x.val ^ 2 := by rw [sq]; exact h.2.1
    refine ⟨U128.checked_add a y, by simp [charge, lift, he], ?_⟩
    rw [← hy]
    have hv := U128.checked_add_bv_spec a y
    cases ha : U128.checked_add a y with
    | none => rw [ha] at hv; exact hv
    | some z => rw [ha] at hv; exact hv.2.1

private theorem accumulate_spec (a : Peaks) (s : Sample) :
    ∃ r, accumulate a s = ok r ∧ match r with
      | none => U128.max < a.sum.val + energy s
      | some b => b.sum.val = a.sum.val + energy s ∧
        b.y.val = max a.y.val s.jump_y.val ∧ b.z.val = max a.z.val s.jump_z.val ∧
        b.k.val = max a.k.val s.material.val := by
  obtain ⟨y, hy, vy⟩ := charge_spec a.sum s.residual_y
  cases y with
  | none =>
    exact ⟨none, by simp [accumulate, hy], by simp only [energy]; omega⟩
  | some y =>
    obtain ⟨z, hz, vz⟩ := charge_spec y s.residual_z
    cases z with
    | none =>
      exact ⟨none, by simp [accumulate, hy, hz], by simp only [energy]; omega⟩
    | some z =>
      simp only [accumulate, hy, hz, bind_tc_ok, energy, ← Nat.add_assoc]
      simp only [UScalar.lt_equiv]
      split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> dsimp <;> omega

variable {n : ℕ}

private def subtotal (s : Fin n → Sample) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), energy (s j)

private theorem subtotal_succ (s : Fin n → Sample) (j : Fin n) :
    subtotal s (j.val + 1) = subtotal s j.val + energy (s j) := by
  have h : Finset.univ.filter (fun i : Fin n ↦ i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin n ↦ i.val < j.val)) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [subtotal, h, Finset.sum_insert (by simp), add_comm, subtotal]

private theorem subtotal_all (s : Fin n → Sample) : subtotal s n = ∑ i, energy (s i) := by
  simp [subtotal]

private structure PrefixBound (s : Fin n → Sample) (a : Peaks) (k : ℕ) : Prop where
  bound : k ≤ n
  sum : a.sum.val = subtotal s k
  peaks : ∀ j : Fin n, j.val < k → (s j).jump_y.val ≤ a.y.val ∧
    (s j).jump_z.val ≤ a.z.val ∧ (s j).material.val ≤ a.k.val
  tight : WithinPeaks s a

theorem scan_spec (p : Parameters) (line : Slice Layer) (s : Fin line.length → Sample)
    (samples : ∀ i : Usize, ∀ hi : i.val < line.length, sample p line i = ok (s ⟨i.val, hi⟩)) :
    spec (measure p line) (fun out ↦ match out with
      | none => U128.max < ∑ i, energy (s i)
      | some a => Measured s a) := by
  unfold Mhd.Generated.HallLayer.measure measure_loop
  apply loop.spec_decr_nat (fun st => line.length - st.2.val)
    (fun st ↦ PrefixBound s st.1 st.2.val)
  · rintro ⟨a, i⟩ ⟨hi, sum, peaks, tight⟩
    dsimp only at hi sum peaks tight
    unfold measure_loop.body
    by_cases h : i < line.len
    · have hlt : i.val < line.length := h
      let j : Fin line.length := ⟨i.val, hlt⟩
      obtain ⟨out, ho, hval⟩ := accumulate_spec a (s j)
      simp only [if_pos h, samples i hlt, bind_tc_ok, show (⟨i.val, hlt⟩ : Fin line.length) = j
        from rfl, ho]
      cases out with
      | none =>
        simp only [spec_ok]
        have sub : subtotal s (j.val + 1) ≤ ∑ i, energy (s i) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        rw [subtotal_succ, show j.val = i.val from rfl, ← sum] at sub
        exact lt_of_lt_of_le hval sub
      | some b =>
        obtain ⟨i', hi', hv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
          (by have : line.length ≤ Usize.max := line.length_ineq; change i.val + 1 ≤ Usize.max; omega))
        change i'.val = i.val + 1 at hv
        simp only [hi', bind_tc_ok, spec_ok]
        obtain ⟨hb, by', bz, bk⟩ := hval
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [hv, hb, sum]
          exact (subtotal_succ s j).symm
        · intro l hl
          by_cases hlj : l = j
          · subst l; omega
          · have hj : l.val ≠ i.val := fun e ↦ hlj (Fin.ext e)
            have := peaks l (by omega)
            omega
        · intro Y Z K bound
          have := tight Y Z K bound
          have hj := bound j
          omega
    · have hn : i.val = line.length := le_antisymm hi (le_of_not_gt h)
      rw [hn, subtotal_all] at sum
      have hpeak (j : Fin line.length) := peaks j (hn.symm ▸ j.isLt)
      simp only [if_neg h, UScalar.le_equiv, Slice.len_val, show (2#usize).val = 2 by rfl]
      split
      · simp only [spec_ok]
        exact ⟨sum, fun j ↦ (hpeak j).1, fun j ↦ (hpeak j).2.1, by omega, fun _ ↦ rfl,
          fun Y Z K bound ↦ ⟨(tight Y Z K bound).1, (tight Y Z K bound).2.1, Nat.zero_le K⟩⟩
      · simp only [spec_ok]
        exact ⟨sum, fun j ↦ (hpeak j).1, fun j ↦ (hpeak j).2.1, fun _ j ↦ (hpeak j).2.2,
          by omega, tight⟩
  · exact ⟨Nat.zero_le _, by simp [subtotal], fun j h ↦ (Nat.not_lt_zero j.val h).elim,
      fun Y Z K _ ↦ ⟨Nat.zero_le Y, Nat.zero_le Z, Nat.zero_le K⟩⟩

end Mhd.LayerCertificate
