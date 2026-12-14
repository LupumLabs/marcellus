import Mhd.Generated.RankOneKypMomentLayout

/-! The Rust factor and coordinate triangles are packed in row order. -/

namespace Mhd.RankOneKypMomentLayout

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.RankOneKypMomentLayout.moment_cover.layout

def offset (n i j : ℕ) :=
  min i j * (2*n - min i j - 1) / 2 + max i j

private theorem slot_spec (n i j : Usize) (hn : n.val ≤ 8) (hi : i.val < n.val)
    (hj : j.val < n.val) :
    ∃ k, slot n i j = ok k ∧ k.val = offset n.val i.val j.val := by
  have large : 4294967295 ≤ Usize.max := Usize.cMax_bound.1
  have ordered (a b : Usize) (ha : a.val < n.val) (hb : b.val < n.val) :
      ∃ k, (do
        massert (b < n)
        let x ← 2#usize * n
        let y ← x - a
        let z ← y - 1#usize
        let p ← a * z
        let q ← p / 2#usize
        q + b) = ok k ∧ k.val = a.val * (2*n.val - a.val - 1) / 2 + b.val := by
    obtain ⟨x, hx, vx⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := n)
      (by change 2 * n.val ≤ Usize.max; omega))
    change x.val = 2 * n.val at vx
    obtain ⟨y, hy, vy, _⟩ := spec_imp_exists (Usize.sub_spec (x := x) (y := a) (by omega))
    obtain ⟨z, hz, vz, _⟩ := spec_imp_exists (Usize.sub_spec (x := y) (y := 1#usize)
      (by change 1 ≤ y.val; omega))
    change z.val = y.val - 1 at vz
    have bound := Nat.mul_le_mul (show a.val ≤ 7 by omega) (show z.val ≤ 16 by omega)
    obtain ⟨p, hp, vp⟩ := spec_imp_exists (Usize.mul_spec (x := a) (y := z) (by omega))
    obtain ⟨q, hq, vq⟩ := spec_imp_exists (Usize.div_spec p (y := 2#usize) (by decide))
    change q.val = p.val / 2 at vq
    obtain ⟨k, hk, vk⟩ := spec_imp_exists (Usize.add_spec (x := q) (y := b) (by omega))
    refine ⟨k, ?_, by rw [vk, vq, vp, vz, vy, vx]⟩
    have hl : b < n := hb
    simp [massert, hl, hx, hy, hz, hp, hq, hk]
  unfold slot offset
  split
  · rename_i h
    have le : i.val ≤ j.val := h
    rw [min_eq_left le, max_eq_right le]
    exact ordered i j hi hj
  · rename_i h
    have le : j.val ≤ i.val := le_of_not_ge h
    rw [min_eq_right le, max_eq_left le]
    exact ordered j i hj hi

theorem factor_spec (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) :
    ∃ k, factor i j = ok k ∧ k.val = offset 4 i.val j.val ∧ k.val < 10 := by
  obtain ⟨k, hk, h⟩ := slot_spec 4#usize i j (by decide) hi hj
  have bounds : ∀ a b : Fin 4, offset 4 a b < 10 := by decide +kernel
  exact ⟨k, hk, h, h ▸ bounds ⟨_,hi⟩ ⟨_,hj⟩⟩

theorem coordinate_spec (i j : Usize) (hi : i.val < 8) (hj : j.val < 8) :
    ∃ k, coordinate i j = ok k ∧ k.val = offset 8 i.val j.val ∧ k.val < 36 := by
  obtain ⟨k, hk, h⟩ := slot_spec 8#usize i j (by decide) hi hj
  have bounds : ∀ a b : Fin 8, offset 8 a b < 36 := by decide +kernel
  exact ⟨k, hk, h, h ▸ bounds ⟨_,hi⟩ ⟨_,hj⟩⟩

theorem factor_unique : ∀ i j a b : Fin 4,
    offset 4 i j = offset 4 a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by decide +kernel

theorem coordinate_unique : ∀ i j a b : Fin 8,
    offset 8 i j = offset 8 a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by decide +kernel

end Mhd.RankOneKypMomentLayout
