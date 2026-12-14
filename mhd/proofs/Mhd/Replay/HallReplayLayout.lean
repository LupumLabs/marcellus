import Mhd.Generated.HallReplay
import Mhd.Hall.HallAdjoint
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! X-fastest dense indices for the periodic Hall stencil. -/

namespace Mhd.HallReplayLayout

open Mhd.HallAdjoint.Periodic

abbrev Site (nx ny nz : ℕ) := Fin nx × Fin ny × Fin nz

/-- The dense index of (x,y,z) is x + nx (y + ny z). -/
def flatten (nx ny nz : ℕ) : Site nx ny nz ≃ Fin (nx * ny * nz) :=
  (Equiv.prodComm (Fin nx) (Fin ny × Fin nz)).trans
    ((((Equiv.prodComm (Fin ny) (Fin nz)).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (by ac_rfl))))

theorem flatten_val (nx ny nz : ℕ) (q : Site nx ny nz) :
    (flatten nx ny nz q).val = q.1.val + nx * (q.2.1.val + ny * q.2.2.val) := rfl

def axisExtent (nx ny nz : ℕ) : Fin 3 → ℕ := ![nx, ny, nz]
def axisStride (nx ny : ℕ) : Fin 3 → ℕ := ![1, nx, nx * ny]

def axisWrap (nx ny nz : ℕ) : Fin 3 → Equiv.Perm (Site nx ny nz) :=
  let w := cartesian nx ny nz
  ![w.x, w.y, w.z]

private def address (low stride extent digit high : ℕ) : ℕ :=
  low + stride * (digit + extent * high)

def minusIndex (site extent stride : ℕ) : ℕ :=
  if site / stride % extent = 0 then site + stride * (extent - 1) else site - stride

def plusIndex (site extent stride : ℕ) : ℕ :=
  if site / stride % extent = extent - 1 then site - stride * (extent - 1) else site + stride

private theorem coordinate_address {low stride n : ℕ} (h : low < stride) (digit : Fin n)
    (high : ℕ) :
    address low stride n digit.val high / stride % n = digit.val := by
  have hs : 0 < stride := by omega
  simp only [address, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt h, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt digit.isLt]

private theorem rotated {n : ℕ} (d : Fin n) :
    (finRotate n d).val = if d.val = n - 1 then 0 else d.val + 1 := by
  cases n with
  | zero => exact d.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases last : d.val = n <;> simp [Fin.ext_iff, last]

private theorem unrotated {n : ℕ} (d : Fin n) :
    ((finRotate n).symm d).val = if d.val = 0 then n - 1 else d.val - 1 := by
  cases n with
  | zero => exact d.elim0
  | succ n =>
    by_cases h : d.val = 0
    · rw [if_pos h]
      have heq : d = 0 := Fin.ext h
      have last : (finRotate (n + 1)).symm d = Fin.last n :=
        (finRotate _).symm_apply_eq.mpr (by rw [heq, finRotate_last])
      exact congrArg Fin.val last
    · apply (coe_finRotate_symm_of_ne_zero (i := d) (fun heq ↦ h (congrArg Fin.val heq))).trans
      rw [if_neg h]

private theorem address_succ (l s n d h : ℕ) :
    address l s n (d + 1) h = address l s n d h + s := by
  unfold address
  ring

private theorem address_last (l s n h : ℕ) :
    address l s n (n - 1) h = address l s n 0 h + s * (n - 1) := by
  unfold address
  ring

private theorem neighbor_digits {l s n : ℕ} (hl : l < s) (d : Fin n) (h : ℕ) :
    minusIndex (address l s n d.val h) n s = address l s n ((finRotate n).symm d).val h ∧
    plusIndex (address l s n d.val h) n s = address l s n (finRotate n d).val h := by
  rw [minusIndex, plusIndex, coordinate_address hl d h, unrotated, rotated]
  constructor
  · by_cases zero : d.val = 0
    · simp only [zero, if_true, address_last]
    · simp only [if_neg zero]
      have prev := address_succ l s n (d.val - 1) h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d.val)] at prev
      omega
  · by_cases last : d.val = n - 1
    · simp only [last, if_true, address_last, Nat.add_sub_cancel]
    · simp only [if_neg last, address_succ]

private theorem axis_digits (nx ny nz : ℕ) (a : Fin 3) (q : Site nx ny nz) :
    let s := axisStride nx ny a
    let n := axisExtent nx ny nz a
    let w := axisWrap nx ny nz a
    ∃ (l h : ℕ) (d : Fin n), l < s ∧
      (flatten nx ny nz q).val = address l s n d.val h ∧
      (flatten nx ny nz (w.symm q)).val = address l s n ((finRotate n).symm d).val h ∧
      (flatten nx ny nz (w q)).val = address l s n (finRotate n d).val h := by
  rcases q with ⟨x, y, z⟩
  dsimp only
  fin_cases a
  · have val (t : Fin nx) : (flatten nx ny nz (t, y, z)).val =
        address 0 1 nx t.val (y.val + ny * z.val) := by simp [flatten_val, address]
    exact ⟨0, _, x, Nat.zero_lt_one, val x, val _, val _⟩
  · have val (t : Fin ny) : (flatten nx ny nz (x, t, z)).val =
        address x.val nx ny t.val z.val := rfl
    exact ⟨_, _, y, x.isLt, val y, val _, val _⟩
  · have inside := (@finProdFinEquiv ny nx (y, x)).isLt
    change x.val + nx * y.val < ny * nx at inside
    rw [Nat.mul_comm ny nx] at inside
    have val (t : Fin nz) : (flatten nx ny nz (x, y, t)).val =
        address (x.val + nx * y.val) (nx * ny) nz t.val 0 := by
      simp only [flatten_val, address, Nat.mul_zero, Nat.add_zero]
      ring
    exact ⟨_, 0, z, inside, val z, val _, val _⟩

/-- Both offsets implement a coordinate rotation, including axes of extent one. -/
theorem neighbor_indices (nx ny nz : ℕ) (axis : Fin 3) (q : Site nx ny nz) :
    let f := flatten nx ny nz
    let n := axisExtent nx ny nz axis
    let s := axisStride nx ny axis
    let w := axisWrap nx ny nz axis
    minusIndex (f q).val n s = (f (w.symm q)).val ∧
    plusIndex (f q).val n s = (f (w q)).val := by
  obtain ⟨l, h, d, inside, index, minus, plus⟩ := axis_digits nx ny nz axis q
  dsimp only
  rw [index, minus, plus]
  exact neighbor_digits inside d h

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Hall.hall_replay.kernel

private theorem axis_bounds (nx ny nz : ℕ) (a : Fin 3) (q : Site nx ny nz) :
    0 < axisExtent nx ny nz a ∧ 0 < axisStride nx ny a ∧
      axisStride nx ny a * axisExtent nx ny nz a ≤ nx * ny * nz := by
  have hz := Nat.le_mul_of_pos_right (nx * ny) q.2.2.pos
  fin_cases a
  · refine ⟨q.1.pos, Nat.zero_lt_one, ?_⟩
    change 1 * nx ≤ nx * ny * nz
    simpa only [one_mul] using (Nat.le_mul_of_pos_right nx q.2.1.pos).trans hz
  · exact ⟨q.2.1.pos, q.1.pos, hz⟩
  · exact ⟨q.2.2.pos, Nat.mul_pos q.1.pos q.2.1.pos, le_rfl⟩

private theorem neighbors_words (site extent stride : Usize)
    (hn : 0 < extent.val) (hs : 0 < stride.val) (band : stride.val * extent.val ≤ Usize.max)
    (minusFits : minusIndex site.val extent.val stride.val ≤ Usize.max)
    (plusFits : plusIndex site.val extent.val stride.val ≤ Usize.max) :
    ∃ minus plus : Usize, neighbors site extent stride = ok (minus, plus) ∧
      minus.val = minusIndex site.val extent.val stride.val ∧
      plus.val = plusIndex site.val extent.val stride.val := by
  have one : (1#usize : Usize).val = 1 := rfl
  obtain ⟨last, lastRun, lastVal, _⟩ := spec_imp_exists (Usize.sub_spec (x := extent)
    (y := 1#usize) (by change 1 ≤ extent.val; omega))
  rw [one] at lastVal
  obtain ⟨quot, quotRun, quotVal⟩ := spec_imp_exists (Usize.div_spec site hs.ne')
  obtain ⟨coord, coordRun, coordVal⟩ := spec_imp_exists (Usize.rem_spec quot hn.ne')
  rw [quotVal] at coordVal
  obtain ⟨wrap, wrapRun, wrapVal⟩ := spec_imp_exists (Usize.mul_spec (x := stride) (y := last)
    (by rw [lastVal]; exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans band))
  rw [lastVal] at wrapVal
  have atZero : coord = 0#usize ↔ site.val / stride.val % extent.val = 0 := by
    rw [UScalar.eq_equiv, coordVal]
    rfl
  have atLast : coord = last ↔ site.val / stride.val % extent.val = extent.val - 1 := by
    rw [UScalar.eq_equiv, coordVal, lastVal]
  have lowBound : stride.val * (site.val / stride.val % extent.val) ≤ site.val := by
    calc
      _ ≤ stride.val * (site.val / stride.val) := Nat.mul_le_mul_left _ (Nat.mod_le ..)
      _ = site.val / stride.val * stride.val := Nat.mul_comm ..
      _ ≤ _ := Nat.div_mul_le_self ..
  have minusSucceeds : ∃ m : Usize,
      (if coord = 0#usize then site + wrap else site - stride) = ok m ∧
      m.val = minusIndex site.val extent.val stride.val := by
    by_cases z : site.val / stride.val % extent.val = 0
    · simp only [minusIndex, if_pos z] at minusFits ⊢
      simpa only [if_pos (atZero.mpr z), ← wrapVal] using
        spec_imp_exists (Usize.add_spec (x := site) (y := wrap) (by rwa [wrapVal]))
    · have lower : stride.val ≤ site.val := by
        calc
          _ = stride.val * 1 := (Nat.mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr z)
          _ ≤ _ := lowBound
      obtain ⟨m, run, val, _⟩ := spec_imp_exists (Usize.sub_spec (x := site) (y := stride) lower)
      exact ⟨m, by rw [if_neg (fun eq ↦ z (atZero.mp eq)), run], by rwa [minusIndex, if_neg z]⟩
  have plusSucceeds : ∃ p : Usize,
      (if coord = last then site - wrap else site + stride) = ok p ∧
      p.val = plusIndex site.val extent.val stride.val := by
    by_cases z : site.val / stride.val % extent.val = extent.val - 1
    · have lower : wrap.val ≤ site.val := by simpa only [wrapVal, z] using lowBound
      obtain ⟨p, run, val, _⟩ := spec_imp_exists (Usize.sub_spec (x := site) (y := wrap) lower)
      exact ⟨p, by rw [if_pos (atLast.mpr z), run], by simpa only [plusIndex, if_pos z, ← wrapVal] using val⟩
    · simp only [plusIndex, if_neg z] at plusFits ⊢
      simpa only [if_neg (fun eq ↦ z (atLast.mp eq))] using
        spec_imp_exists (Usize.add_spec (x := site) (y := stride) plusFits)
  obtain ⟨m, minusRun, minusVal⟩ := minusSucceeds
  obtain ⟨p, plusRun, plusVal⟩ := plusSucceeds
  refine ⟨m, p, ?_, minusVal, plusVal⟩
  simp only [neighbors, lastRun, quotRun, coordRun, wrapRun, minusRun, bind_tc_ok]
  split <;> rename_i branch
  · simp only [if_pos branch] at plusRun
    simp only [plusRun, bind_tc_ok]
  · simp only [if_neg branch] at plusRun
    simp only [plusRun, bind_tc_ok]

/-- The extracted word operations succeed, returning the two dense rows
selected by the inverse and forward periodic coordinate permutations. -/
theorem neighbors_cartesian (nx ny nz : ℕ) (fits : nx * ny * nz ≤ Usize.max)
    (axis : Fin 3) (q : Site nx ny nz) (site extent stride : Usize)
    (hsite : site.val = (flatten nx ny nz q).val)
    (hext : extent.val = axisExtent nx ny nz axis) (hstride : stride.val = axisStride nx ny axis) :
    ∃ minus plus : Usize, neighbors site extent stride = ok (minus, plus) ∧
      minus.val = (flatten nx ny nz ((axisWrap nx ny nz axis).symm q)).val ∧
      plus.val = (flatten nx ny nz (axisWrap nx ny nz axis q)).val := by
  obtain ⟨hn, hs, band⟩ := axis_bounds nx ny nz axis q
  obtain ⟨hm, hp⟩ := neighbor_indices nx ny nz axis q
  rw [← hsite, ← hext, ← hstride] at hm hp
  rw [← hext] at hn band
  rw [← hstride] at hs band
  have mf := (flatten nx ny nz ((axisWrap nx ny nz axis).symm q)).isLt
  have pf := (flatten nx ny nz (axisWrap nx ny nz axis q)).isLt
  obtain ⟨m, p, run, mval, pval⟩ := neighbors_words site extent stride hn hs (band.trans fits)
    (by rw [hm]; exact mf.le.trans fits) (by rw [hp]; exact pf.le.trans fits)
  exact ⟨m, p, run, mval.trans hm, pval.trans hp⟩

end Mhd.HallReplayLayout
