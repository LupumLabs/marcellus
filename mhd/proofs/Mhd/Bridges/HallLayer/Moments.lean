import Mhd.Bridges.HallLayer.Resistance

/-! Positive linear hat moments to raw and corrected two-cell links. -/

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallResistance

abbrev Valid (a : HatMoments) : Prop :=
  0 < a.left.val ∧ a.left.val < 2^31 ∧ 0 < a.right.val ∧ a.right.val < 2^31

theorem hat_moments_spec (l r : U32) :
    hat_moments l r = ok (if Valid ⟨l, r⟩ then some ⟨l, r⟩ else none) := by
  simp only [hat_moments, Valid, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv,
    show (0#u32).val = 0 by rfl, show (2147483647#u32).val = 2147483647 by rfl]
  split_ifs <;> first | rfl | omega

variable {x : Slice HatMoments} {out : Slice Link}

def Matches (x : Slice HatMoments) (j : Fin x.length) (a : Link) : Prop :=
  let here := x.val.get j
  let following := x.val.get (finRotate x.length (finRotate x.length j))
  a.discrete.val = here.right.val + following.left.val ∧
    a.reference.val = here.left.val + here.right.val

def Filled (x : Slice HatMoments) (out : Slice Link) (k : ℕ) : Prop :=
  out.length = x.length ∧ ∀ j : Fin x.length, j.val < k →
    ∃ a, out.val[j.val]? = some a ∧ Matches x j a

private theorem read_at (j : Fin x.length) (a : Usize) (ha : a.val = j.val) :
    x.index_usize a = ok (x.val.get j) := by
  obtain ⟨b, hb, rfl⟩ := spec_imp_exists (Slice.index_usize_spec x a (ha.symm ▸ j.isLt))
  rw [hb]
  simp [ha]

private theorem fill (valid : ∀ j, Valid (x.val.get j)) (size : out.length = x.length) :
    spec (corrected_links_loop x out x.len 0#usize) (fun y ↦ Filled x y x.length) := by
  unfold corrected_links_loop
  apply loop.spec_decr_nat (fun st ↦ x.length - st.2.val)
    (fun st ↦ Filled x st.1 st.2.val)
  · rintro ⟨y, i⟩ ⟨len, prev⟩
    change y.length = x.length at len
    dsimp only at prev
    unfold corrected_links_loop.body
    by_cases lt : i < x.len
    · have hi : i.val < x.length := lt
      let j : Fin x.length := ⟨i.val, hi⟩
      let rot := finRotate x.length
      obtain ⟨b, hb, vb⟩ := Resistance.advance (x := x) j i rfl
      obtain ⟨c, hc, vc⟩ := Resistance.advance (x := x) (rot j) b vb
      let a := x.val.get j
      let z := x.val.get (rot (rot j))
      have va : Valid a := valid _
      have vz : Valid z := valid _
      unfold Valid at va vz
      obtain ⟨s, hs, vs⟩ := spec_imp_exists (U32.add_spec (x := a.right) (y := z.left)
        (by rw [U32.max_eq]; omega))
      obtain ⟨r, hr, vr⟩ := spec_imp_exists (U32.add_spec (x := a.left) (y := a.right)
        (by rw [U32.max_eq]; omega))
      let row : Link := ⟨s, r⟩
      have inside : i.val < y.length := by rwa [len]
      obtain ⟨_, wrote, rfl⟩ := spec_imp_exists (Slice.update_spec y i row inside)
      obtain ⟨k, hk, vk⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (hi.trans_le x.length_ineq))
      change k.val = i.val + 1 at vk
      have here : x.index_usize i = ok a := read_at j i rfl
      have following : x.index_usize c = ok z := read_at _ c vc
      simp only [if_pos lt, here, hb, hc, following, hs, hr, bind_tc_ok, row] at wrote ⊢
      simp only [wrote, hk, bind_tc_ok, spec_ok]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · simpa [Slice.set, Slice.setAtNat] using len
      · intro m hm
        by_cases same : m.val = i.val
        · have e : m = j := Fin.ext same
          subst m
          exact ⟨row, by simp [Slice.set, Slice.setAtNat, j, inside, row], vs, vr⟩
        · obtain ⟨t, ht, vt⟩ := prev m (by omega)
          exact ⟨t, by simpa [Slice.set, Slice.setAtNat, Ne.symm same] using ht, vt⟩
    · have ge : x.length ≤ i.val := le_of_not_gt lt
      simp only [if_neg lt, spec_ok]
      exact ⟨len, fun j hj ↦ prev j (hj.trans_le ge)⟩
  · exact ⟨size, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩

/-- No output writes precede rejection. Every successful row uses the center two sites ahead. -/
theorem corrected_links_spec (x : Slice HatMoments) (out : Slice Link)
    (valid : ∀ j, Valid (x.val.get j)) :
    if x.length < 3 then corrected_links x out = ok (.Err .ShortPeriod, out)
    else if out.length ≠ x.length then corrected_links x out = ok (.Err .LengthMismatch, out)
    else ∃ y, corrected_links x out = ok (.Ok (), y) ∧ Filled x y x.length := by
  simp only [corrected_links, UScalar.lt_equiv, Slice.len_val, show (3#usize).val = 3 by rfl,
    bne_iff_ne, ne_eq, UScalar.eq_equiv]
  split
  · rfl
  split
  · rfl
  rename_i h
  obtain ⟨y, hy, vy⟩ := spec_imp_exists (fill valid (out := out) (not_not.mp h))
  exact ⟨y, by rw [hy]; rfl, vy⟩

end Mhd.LayerCertificate.Moments
