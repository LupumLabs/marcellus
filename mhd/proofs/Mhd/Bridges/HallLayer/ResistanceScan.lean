import Mhd.Bridges.HallLayer.Period
import Mhd.Generated.HallResistance
import Mhd.Hall.Layer.Chain

/-! The extracted scan takes the maximum over all prefixes of one centered chain. -/

namespace Mhd.LayerCertificate.Resistance

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallResistance
open Mhd.HallLayer.Chain

variable {x : Slice Link} (hn : 3 ≤ x.length) (start : ℕ)

def atSite (x : Slice Link) (j : Fin x.length) : Link := x.val.get j

def edge (i : ℕ) := atSite x (link hn start i)

def positive (a : Link) : Prop := 0 < a.discrete.val ∧ 0 < a.reference.val

def difference (a : Link) : ℤ := (a.discrete.val : ℤ) - a.reference.val

def drift (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, difference (edge hn start i)

structure Measured (k : ℕ) (total : I128) (peak : U128) : Prop where
  valid : ∀ i < k, positive (edge hn start i)
  sum : total.val = drift hn start k
  bound : ∀ i ≤ k, |drift hn start i| ≤ (peak.val : ℤ)
  attained : ∃ i ≤ k, |drift hn start i| = (peak.val : ℤ)

def Invalid (x : Slice Link) (e : ResistanceError) : Prop :=
  match e with
  | .ShortPeriod => x.length < 3
  | .Zero c => ∃ j : Fin x.length, c.val = j.val ∧ ¬ positive (atSite x j)

theorem advance {α : Type} {x : Slice α} (j : Fin x.length) (a : Usize) (ha : a.val = j.val) :
    ∃ b, Mhd.Generated.HallResistance.next a x.len = ok b ∧
      b.val = (finRotate x.length j).val := by
  have h : a.val < x.len.val := ha.symm ▸ j.isLt
  obtain ⟨b, hb, hv⟩ := next_spec a x.len h
  rw [show (⟨a.val, h⟩ : Fin x.len.val) = j from Fin.ext ha] at hv
  exact ⟨b, hb, hv⟩

private theorem lookup (j : Fin x.length) (a : Usize) (ha : a.val = j.val) :
    x.index_usize a = ok (atSite x j) := by
  obtain ⟨b, hb, rfl⟩ := spec_imp_exists (Slice.index_usize_spec x a (ha.symm ▸ j.isLt))
  rw [hb]
  simp [atSite, ha]

private theorem delta (a : Link) :
    ∃ d, UScalar.hcast .I128 a.discrete - UScalar.hcast .I128 a.reference = ok d ∧
      d.val = difference a ∧ |d.val| ≤ 2 ^ 32 := by
  have hd : a.discrete.val < 2 ^ 32 := a.discrete.hmax
  have hr : a.reference.val < 2 ^ 32 := a.reference.hmax
  obtain ⟨d, h, v⟩ := spec_imp_exists (I128.sub_spec (x := UScalar.hcast .I128 a.discrete)
    (y := UScalar.hcast .I128 a.reference)
    (by rw [I128.min_eq, widen_u32, widen_u32]; omega)
    (by rw [I128.max_eq, widen_u32, widen_u32]; omega))
  rw [widen_u32, widen_u32] at v
  exact ⟨d, h, v, abs_le.mpr (by omega)⟩

private theorem extend {i : ℕ} {t : I128} {p : U128} (h : Measured hn start i t p)
    (hi : i < x.length) (ha : positive (edge hn start i)) :
    ∃ d t' m, UScalar.hcast .I128 (edge hn start i).discrete -
        UScalar.hcast .I128 (edge hn start i).reference = ok d ∧
      t + d = ok t' ∧ magnitude t' = ok m ∧
      Measured hn start (i + 1) t' (if p < m then m else p) := by
  obtain ⟨d, hd, vd, bd⟩ := delta (edge hn start i)
  have b : |t.val| ≤ (i : ℤ) * 2 ^ 32 := by
    rw [h.sum, drift]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have aux (j : ℕ) : |difference (edge hn start j)| ≤ (2 : ℤ) ^ 32 := by
      obtain ⟨_, _, v, b⟩ := delta (edge hn start j)
      rwa [v] at b
    simpa using Finset.sum_le_sum (s := Finset.range i) fun j _ ↦ aux j
  have len : x.length ≤ 2 ^ 64 := by
    have hl : x.length ≤ Usize.max := x.length_ineq
    rcases Usize.bounds_eq with he | he <;> rw [he] at hl
    · rw [U32.max_eq] at hl; omega
    · rw [U64.max_eq] at hl; omega
  have bt := abs_le.mp b
  have dd := abs_le.mp bd
  obtain ⟨u, hu, vu⟩ := spec_imp_exists (I128.add_spec (x := t) (y := d)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  obtain ⟨m, hm, vm⟩ := magnitude_spec u (by omega)
  have hs : u.val = drift hn start (i+1) := by
    rw [vu, h.sum, vd, drift, drift, Finset.sum_range_succ]
  rw [hs] at vm
  refine ⟨d, u, m, hd, hu, hm, ?_, hs, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact h.valid j hlt
    · exact ha
  · intro j hj
    simp only [UScalar.lt_equiv]
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have := h.bound j (Nat.le_of_lt_succ hlt)
      split <;> omega
    · split <;> omega
  · simp only [UScalar.lt_equiv]
    split
    · exact ⟨i+1, le_rfl, vm.symm⟩
    · obtain ⟨j, hj, vj⟩ := h.attained
      exact ⟨j, by omega, vj⟩

private structure Progress (limit : ℕ) (a : Usize) (t : I128) (p : U128) (i : Usize) : Prop where
  bound : i.val ≤ limit
  position : a.val = (node hn start i.val).val
  measured : Measured hn start i.val t p

theorem scan_spec (a limit : Usize) (ha : a.val = start) (hs : start < x.length)
    (hl : limit.val = count x.length) :
    spec (scan x a limit) (fun out ↦ match out with
      | .Err e => Invalid x e
      | .Ok b => Measured hn start (count x.length) b.total b.peak) := by
  unfold scan scan_loop
  apply loop.spec_decr_nat (fun st ↦ limit.val - st.2.2.2.val)
    (fun st ↦ Progress hn start limit.val st.1 st.2.1 st.2.2.1 st.2.2.2)
  · rintro ⟨j, t, p, i⟩ ⟨hi, hj, measured⟩
    dsimp only at hi hj measured
    unfold scan_loop.body
    by_cases h : i < limit
    · have lt : i.val < limit.val := h
      have ilt : i.val < x.length := by unfold count at hl; split at hl <;> omega
      obtain ⟨c, hc, vc⟩ := advance (x := x) _ j hj
      rw [rotate_node] at vc
      obtain ⟨b, hb, vb⟩ := advance (x := x) _ c vc
      rw [rotate_link] at vb
      have read : x.index_usize c = ok (edge hn start i.val) := lookup _ c vc
      simp only [if_pos h, hc, read, bind_tc_ok, UScalar.eq_equiv, show (0#u32).val = 0 by rfl]
      split
      · simp only [spec_ok]
        exact ⟨_, vc, fun hp ↦ by change positive (edge hn start i.val) at hp; have := hp.1; omega⟩
      split
      · simp only [spec_ok]
        exact ⟨_, vc, fun hp ↦ by change positive (edge hn start i.val) at hp; have := hp.2; omega⟩
      obtain ⟨d, u, m, hd, hu, hm, hm'⟩ :=
        extend hn start measured ilt (by unfold positive; omega)
      obtain ⟨k, hk, vk⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by have : x.length ≤ Usize.max := x.length_ineq; change i.val + 1 ≤ Usize.max; omega))
      change k.val = i.val + 1 at vk
      simp only [lift, hd, hu, hm, hb, hk, bind_tc_ok]
      split <;> rename_i hpeak <;> simp only [hpeak, ↓reduceIte, bind_tc_ok, spec_ok] at hm' ⊢ <;>
        exact ⟨⟨by omega, vk.symm ▸ vb, vk.symm ▸ hm'⟩, by omega⟩
    · have he : i.val = count x.length := (le_antisymm hi (le_of_not_gt h)).trans hl
      simp only [if_neg h, spec_ok]
      exact he ▸ measured
  · refine ⟨Nat.zero_le _, ?_, ?_⟩
    · simpa [node, Nat.mod_eq_of_lt hs] using ha
    · exact ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, by simp [drift],
        fun j hj ↦ by simp [Nat.eq_zero_of_le_zero hj, drift], ⟨0, le_rfl, by simp [drift]⟩⟩

end Mhd.LayerCertificate.Resistance
