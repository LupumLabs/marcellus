import Mhd.Bridges.HallLayer.Row
import Mhd.Bridges.HallLayer.Scan

/-! Bind all five stencil positions to their periodic neighbors in the input slice. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallLayer

private theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [coe_finRotate]; simp [Fin.ext_iff]

private theorem prev_val {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  have h := rotate_val ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h
  split_ifs at * <;> omega

theorem next_spec (i n : Usize) (hi : i.val < n.val) :
    ∃ j, after i n = ok j ∧ j.val = (finRotate n.val ⟨i.val, hi⟩).val := by
  obtain ⟨k, hk, hv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by
      rw [Usize.max, Usize.numBits]
      change i.val + 1 ≤ 2 ^ UScalarTy.Usize.numBits - 1
      have := n.hmax
      omega))
  change k.val = i.val + 1 at hv
  simp only [after, hk, bind_tc_ok, rotate_val, UScalar.eq_equiv, hv]
  split
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, hv⟩

private theorem prev_spec (i n : Usize) (hi : i.val < n.val) :
    ∃ j, before i n = ok j ∧ j.val = ((finRotate n.val).symm ⟨i.val, hi⟩).val := by
  simp only [before, prev_val, UScalar.eq_equiv, show (0#usize).val = 0 by rfl]
  split
  · obtain ⟨j, hj, hv, _⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize)
      (by change 1 ≤ n.val; omega))
    exact ⟨j, hj, hv⟩
  · obtain ⟨j, hj, hv, _⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize)
      (by change 1 ≤ i.val; omega))
    exact ⟨j, hj, hv⟩

private theorem read_layer (x : Slice Layer) (i : Usize) (j : Fin x.length) (h : i.val = j.val) :
    x.index_usize i = ok (values x j) := by
  obtain ⟨a, ha, rfl⟩ := spec_imp_exists (Slice.index_usize_spec x i (h.symm ▸ j.isLt))
  rw [ha]
  simp [values, h]

private theorem sample_row (p : Parameters) (x : Slice Layer) (i : Usize)
    (hi : i.val < x.length) :
    let j : Fin x.length := ⟨i.val, hi⟩
    let prev := (finRotate x.length).symm
    let next := finRotate x.length
    sample p x i = row p (values x (prev (prev j))) (values x (prev j)) (values x j)
      (values x (next j)) (values x (next (next j))) := by
  intro j prev next
  obtain ⟨l, hl, vl⟩ := prev_spec i x.len hi
  obtain ⟨r, hr, vr⟩ := next_spec i x.len hi
  obtain ⟨ll, hll, vll⟩ := prev_spec l x.len (vl.symm ▸ (prev j).isLt)
  obtain ⟨rr, hrr, vrr⟩ := next_spec r x.len (vr.symm ▸ (next j).isLt)
  rw [show (⟨l.val, _⟩ : Fin x.len.val) = prev j from Fin.ext vl] at vll
  rw [show (⟨r.val, _⟩ : Fin x.len.val) = next j from Fin.ext vr] at vrr
  simp only [sample, hl, hr, hll, hrr, read_layer x ll _ vll, read_layer x l _ vl,
    read_layer x i j rfl, read_layer x r _ vr, read_layer x rr _ vrr, bind_tc_ok]
  rfl

theorem measure_spec (p : Parameters) (x : Slice Layer) :
    ∃ s out, Rows p (values x) s ∧ Mhd.Generated.HallLayer.measure p x = ok out ∧
      match out with
      | none => U128.max < ∑ i, energy (s i)
      | some a => Measured s a := by
  let v := values x
  let prev := (finRotate x.length).symm
  let next := finRotate x.length
  choose s hs using fun i ↦ row_spec p (v (prev (prev i))) (v (prev i)) (v i)
    (v (next i)) (v (next (next i)))
  obtain ⟨out, ho, hv⟩ := spec_imp_exists (scan_spec p x s fun i hi ↦
    (sample_row p x i hi).trans (hs ⟨i.val, hi⟩).1)
  exact ⟨s, out, fun i ↦ (hs i).2, ho, hv⟩

end Mhd.LayerCertificate
