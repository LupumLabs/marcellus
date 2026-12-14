import Mhd.Bridges.HallLayer.Link

/-! The captured production loop builds both columns used by the integral evaluator. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result ControlFlow WP alloc.vec
open Mhd.Generated.HallPrimitive Mhd.Generated.HallPrimitive.enclosure
open Mhd.Generated.HallPrimitive.construction

/-- The evaluator only reads heights inside the supplied period. -/
def heights (bands : Slice Band) (side : Band → U64) (j : ℕ) : ℕ :=
  if hj : j < bands.length then (side bands.val[j]).val else 0

/-- At cursor `i`, all earlier segments are fixed and the accumulator
is exactly the exclusive prefix for the next segment. -/
private structure Filled (p : Prefix) (h : ℕ → ℕ) (i : ℕ) : Prop where
  length : p.bins.val.length = i
  rows : ∀ j (hj : j < p.bins.val.length),
    p.bins.val[j].before.val = ∑ k ∈ Finset.range j, h k ∧ p.bins.val[j].height.val = h j
  total : p.sum.val = ∑ k ∈ Finset.range i, h k
  bound : p.sum.val ≤ i * 2 ^ 64

private theorem empty_filled (h : ℕ → ℕ) :
    Filled ⟨Vec.new Segment, 0#u128⟩ h 0 :=
  ⟨rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simp, by simp⟩

private theorem Filled.push {p : Prefix} {h : ℕ → ℕ} {i : ℕ}
    (filled : Filled p h i) (room : i < Usize.max) (size : i < 65535)
    (x : U64) (hx : x.val = h i) :
    ∃ q, p.push x = ok q ∧ Filled q h (i + 1) := by
  obtain ⟨v, hv, rows⟩ := spec_imp_exists
    (Vec.push_spec p.bins ⟨p.sum, x⟩ (filled.length.symm ▸ room))
  have bound := filled.bound
  obtain ⟨s, hs, vs⟩ := extend_spec p.sum x (by omega)
  refine ⟨⟨v, s⟩, by simp only [Prefix.push, hv, hs, bind_tc_ok], ?_⟩
  constructor
  · simp [rows, filled.length]
  · dsimp only
    rw [rows]
    intro j hj
    by_cases hlt : j < p.bins.val.length
    · rw [List.getElem_append_left hlt]
      exact filled.rows j hlt
    · simp only [List.length_append, List.length_cons, List.length_nil] at hj
      have eq : j = i := by have := filled.length; omega
      subst j
      rw [List.getElem_append_right filled.length.le]
      simp [filled.length, filled.total, hx]
  · dsimp only
    rw [vs, filled.total, hx, Finset.sum_range_succ]
  · dsimp only
    have : x.val < 2 ^ 64 := x.hmax
    omega

private theorem Filled.table {p : Prefix} {h : ℕ → ℕ} {i : ℕ}
    (filled : Filled p h i) (pos : 0 < i) (size : i ≤ 65535) :
    Table p.bins.deref p.sum h := by
  have length : p.bins.deref.length = i := filled.length
  exact ⟨by rwa [length], by rwa [length], fun j ↦ (filled.rows j.val j.isLt).1,
    fun j ↦ (filled.rows j.val j.isLt).2, by rw [length, filled.total]⟩

/-- Both tables describe the same period, with heights read directly
from the corresponding endpoints of the input bands. -/
structure Built (bands : Slice Band) (low high : Prefix) : Prop where
  lowSize : low.bins.deref.length = bands.length
  highSize : high.bins.deref.length = bands.length
  lower : Table low.bins.deref low.sum (heights bands Band.lower)
  upper : Table high.bins.deref high.sum (heights bands Band.upper)

private structure Progress (bands : Slice Band) (low high : Prefix) (i : Usize) : Prop where
  bound : i.val ≤ bands.length
  lower : Filled low (heights bands Band.lower) i.val
  upper : Filled high (heights bands Band.upper) i.val

/-- Reservation does not change either empty vector's contents. The count
check suffices for every lookup, push, sum and cursor increment. -/
theorem build_spec (bands : Slice Band) (pos : 0 < bands.length) (size : bands.length ≤ 65535) :
    ∃ low high, build bands (Vec.new Segment) (Vec.new Segment) = ok (low, high) ∧
      Built bands low high := by
  suffices spec (build bands (Vec.new Segment) (Vec.new Segment))
      (fun out ↦ Built bands out.1 out.2) by
    obtain ⟨⟨low, high⟩, run, built⟩ := spec_imp_exists this
    exact ⟨low, high, run, built⟩
  unfold build build_loop
  apply loop.spec_decr_nat (fun st ↦ bands.length - st.2.2.val)
    (fun st ↦ Progress bands st.1 st.2.1 st.2.2)
  · rintro ⟨low, high, i⟩ ⟨bound, lower, upper⟩
    dsimp only at bound lower upper
    unfold build_loop.body
    by_cases lt : i < bands.len
    · have hi : i.val < bands.length := lt
      have room := hi.trans_le bands.length_ineq
      obtain ⟨band, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec bands i hi)
      obtain ⟨a, ha, la⟩ := lower.push room (hi.trans_le size) bands.val[i.val].lower
        (by simp only [heights, dif_pos hi])
      obtain ⟨b, hb, ub⟩ := upper.push room (hi.trans_le size) bands.val[i.val].upper
        (by simp only [heights, dif_pos hi])
      obtain ⟨k, hk, vk⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) room)
      change k.val = i.val + 1 at vk
      simp only [if_pos lt, read, ha, hb, hk, bind_tc_ok, spec_ok]
      exact ⟨⟨by omega, vk.symm ▸ la, vk.symm ▸ ub⟩, by omega⟩
    · have eq : i.val = bands.length := le_antisymm bound (le_of_not_gt lt)
      rw [eq] at lower upper
      simp only [if_neg lt, spec_ok]
      exact ⟨lower.length, upper.length, lower.table pos size, upper.table pos size⟩
  · exact ⟨Nat.zero_le _, empty_filled _, empty_filled _⟩

/-- Checks performed outside the captured builder by `new` and `on_grid`.
The ordered endpoints are those of the original input, before any pushes. -/
structure Registration (bands : Slice Band) where
  n : U32
  bins : U16
  periods : U32
  phase : U64
  scale : U64
  unit : 0 < scale.val
  length : bands.length = bins.val
  count : 0 < bins.val
  ordered : ∀ j : Fin bands.length, 0 < (bands.val.get j).lower.val ∧
    (bands.val.get j).lower.val ≤ (bands.val.get j).upper.val
  extent : 3 ≤ n.val
  repeats : 0 < periods.val
  origin : phase.val < n.val * bins.val

variable {bands : Slice Band} {low high : Prefix}

/-- Supply the two evaluator invariants from the constructed vectors. -/
def Built.profile (built : Built bands low high) (r : Registration bands) : Profile where
  n := r.n
  bins := r.bins
  periods := r.periods
  phase := r.phase
  scale := r.scale
  low := low.bins.deref
  high := high.bins.deref
  lowSum := low.sum
  highSum := high.sum
  lo := heights bands Band.lower
  hi := heights bands Band.upper
  extent := r.extent
  count := r.count
  repeats := r.repeats
  origin := r.origin
  unit := r.unit
  lowSize := built.lowSize.trans r.length
  highSize := built.highSize.trans r.length
  lower := built.lower
  upper := built.upper
  ordered := by
    intro j hj
    have h : j < bands.length := r.length.symm ▸ hj
    simp only [heights, dif_pos h]
    exact r.ordered ⟨j, h⟩

/-- Any successful captured build, with the original registration checks,
instantiates the exact input profile and returns its two evaluator columns. -/
theorem profile_of_build (r : Registration bands)
    (run : build bands (Vec.new Segment) (Vec.new Segment) = ok (low, high)) :
    ∃ p : Profile, p.n = r.n ∧ p.bins = r.bins ∧ p.periods = r.periods ∧
      p.phase = r.phase ∧ p.scale = r.scale ∧
      p.lo = heights bands Band.lower ∧ p.hi = heights bands Band.upper ∧
      column low = ok ⟨p.low, p.lowSum⟩ ∧ column high = ok ⟨p.high, p.highSum⟩ := by
  have size : bands.length ≤ 65535 := by
    rw [r.length]
    have : r.bins.val < 2 ^ 16 := r.bins.hmax
    omega
  obtain ⟨a, b, done, built⟩ := build_spec bands (r.length.symm ▸ r.count) size
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (done.symm.trans run))
  exact ⟨built.profile r, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Mhd.LayerCertificate.Primitive
