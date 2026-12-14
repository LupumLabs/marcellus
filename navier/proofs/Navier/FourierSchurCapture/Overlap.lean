import Navier.FourierSchurCapture.Gram

/-! The scan bounds both offsets of every nonzero. Intersecting two such
bands retains every nonzero signed product, including fill at matrix zeros. -/

namespace Navier.FourierSchurCapture.Gram

open Aeneas Aeneas.Std Result ControlFlow WP
open Navier.CheckedLoop
open NavierFourierSchurCapture hom_poly.schur

set_option autoImplicit false
set_option warningAsError true

variable {n : ℕ} {A : Fin n → Fin n → ℤ} {factor : Slice I64}
  {size : Usize} {band : Usize × Usize}

private theorem sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (a.val - b.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.sub_le _ _) a.hBounds

private theorem extend {width a b out : Usize}
    (run : (if core.num.Usize.saturating_sub a b > width
      then ok (core.num.Usize.saturating_sub a b) else ok width) = ok out) :
    width.val ≤ out.val ∧ a.val ≤ b.val + out.val := by
  simp only [gt_iff_lt, UScalar.lt_equiv, sub_val] at run
  split at run <;> cases Result.ok.inj run <;> (try simp only [sub_val]) <;> omega

private theorem band_row (ha : Matches A factor) (hn : size.val = n)
    {i lo hi : Usize} (inside : i.val < n) (r c : Fin n) (nz : A c r ≠ 0)
    (prior : r.val < i.val → r.val ≤ c.val + lo.val ∧ c.val ≤ r.val + hi.val)
    (run : factor_band_loop0_loop0 factor size lo hi i 0#usize = ok band) :
    r.val ≤ i.val → r.val ≤ c.val + band.1.val ∧ c.val ≤ r.val + band.2.val := by
  unfold factor_band_loop0_loop0 at run
  refine loop_of_ok run (fun s =>
    r.val < i.val ∨ (r.val = i.val ∧ c.val < s.2.2.val) →
    r.val ≤ c.val + s.1.val ∧ c.val ≤ r.val + s.2.1.val) ?_ ?_
  · simpa using prior
  rintro ⟨l, u, k⟩ prev flow call
  dsimp only at prev call
  by_cases more : k < size
  · have hk : k.val < n := hn ▸ (UScalar.lt_equiv _ _).mp more
    simp only [factor_band_loop0_loop0.body, if_pos more, lift, bind_tc_ok, bne_iff_ne] at call
    obtain ⟨_, base, call⟩ := bind_ok_of_ok call
    obtain ⟨_, index, call⟩ := bind_ok_of_ok call
    obtain ⟨x, read, call⟩ := bind_ok_of_ok call
    obtain ⟨⟨l', u'⟩, update, call⟩ := bind_ok_of_ok call
    obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
    cases Result.ok.inj call
    dsimp only
    rw [next_val adv]
    have step : l.val ≤ l'.val ∧ u.val ≤ u'.val ∧
        (x ≠ 0#i64 → i.val ≤ k.val + l'.val ∧ k.val ≤ i.val + u'.val) := by
      split at update
      · obtain ⟨_, lower, update⟩ := bind_ok_of_ok update
        obtain ⟨_, upper, update⟩ := bind_ok_of_ok update
        cases Result.ok.inj update
        exact ⟨(extend lower).1, (extend upper).1, fun _ => ⟨(extend lower).2, (extend upper).2⟩⟩
      · cases Result.ok.inj update
        exact ⟨le_rfl, le_rfl, fun h => False.elim (by contradiction)⟩
    intro visited
    by_cases earlier : r.val < i.val ∨ r.val = i.val ∧ c.val < k.val
    · have := prev earlier
      omega
    have er : r = ⟨i.val, inside⟩ := Fin.ext (by dsimp; omega)
    have ec : c = ⟨k.val, hk⟩ := Fin.ext (by dsimp; omega)
    subst r c
    apply step.2.2
    intro zero
    apply nz
    rw [← read_entry ha hn inside hk base index read, zero]
    rfl
  · simp only [factor_band_loop0_loop0.body, if_neg more, Result.ok.injEq] at call
    subst flow
    rintro rfl visited
    have := (UScalar.lt_equiv _ _).not.mp more
    exact prev (by omega)

/-- Columns of the transpose are rows of the stored factor. -/
def Covers (A : Fin n → Fin n → ℤ) (band : Usize × Usize) : Prop :=
  ∀ c r, A c r ≠ 0 → r.val ≤ c.val + band.1.val ∧ c.val ≤ r.val + band.2.val

theorem factor_band_covers (ha : Matches A factor) (hn : size.val = n)
    (run : factor_band factor size = ok band) : Covers A band := by
  intro c r nz
  unfold factor_band factor_band_loop0 at run
  refine loop_of_ok run (fun s =>
    r.val < s.2.2.val → r.val ≤ c.val + s.1.val ∧ c.val ≤ r.val + s.2.1.val) ?_ ?_
  · simp
  rintro ⟨l, u, i⟩ prior flow call
  dsimp only at prior call
  by_cases more : i < size
  · have hi : i.val < n := hn ▸ (UScalar.lt_equiv _ _).mp more
    simp only [factor_band_loop0.body, if_pos more] at call
    obtain ⟨⟨l', u'⟩, row, call⟩ := bind_ok_of_ok call
    obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
    cases Result.ok.inj call
    dsimp only
    rw [next_val adv, Nat.lt_succ_iff]
    exact band_row ha hn hi r c nz prior row
  · simp only [factor_band_loop0.body, if_neg more, Result.ok.injEq] at call
    subst flow
    rintro rfl
    have := (UScalar.lt_equiv _ _).not.mp more
    exact prior (by omega)

theorem overlap_dot_exact (ha : Matches A factor) (hn : size.val = n) (cover : Covers A band)
    {i j : Usize} (hi : i.val < n) (hj : j.val < n) {out : I128}
    (run : overlap_dot factor size i j band = ok out) :
    out.val = ∑ k, A k ⟨i.val, hi⟩ * A k ⟨j.val, hj⟩ := by
  obtain ⟨l, u⟩ := band
  simp only [overlap_dot, lift, bind_tc_ok] at run
  obtain ⟨⟨first, last⟩, order, run⟩ := bind_ok_of_ok run
  obtain ⟨top, add, run⟩ := bind_ok_of_ok run
  obtain ⟨limit, inc, run⟩ := bind_ok_of_ok run
  have topVal : top.val = first.val + u.val := unsigned add
  obtain ⟨stop, check, value⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec size limit)
  rw [check, bind_tc_ok] at run
  have stopVal : stop.val = min n (first.val + u.val + 1) := by
    rw [value, core.cmp.impls.OrdUsize.min_val, hn, next_val inc, topVal]
  refine dot_range_exact ha hn hi hj (by rw [stopVal]; exact min_le_left _ _) ?_ run
  intro k nz
  have left := cover k ⟨i.val, hi⟩ (left_ne_zero_of_mul nz)
  have right := cover k ⟨j.val, hj⟩ (right_ne_zero_of_mul nz)
  dsimp only at left right
  rw [sub_val, stopVal]
  split at order <;> cases Result.ok.inj order <;> omega

end Navier.FourierSchurCapture.Gram
