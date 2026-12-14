import Mhd.Generated.NativeCtReplay
import Mhd.Replay.NativeCtReplayArithmetic

/-! The dense native arrays use the same Cartesian wrap as the Hall grid. -/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel (Layout neighbors site_neighbors)
open Mhd.HallReplayRows (Row component)
open Mhd.HallReplayLayout (axisWrap)

abbrev Site (layout : Layout) :=
  Mhd.HallReplayLayout.Site layout.nx.val layout.ny.val layout.nz.val

abbrev index (layout : Layout) :=
  Mhd.HallReplayLayout.flatten layout.nx.val layout.ny.val layout.nz.val

abbrev wraps (layout : Layout) :=
  HallAdjoint.Periodic.cartesian layout.nx.val layout.ny.val layout.nz.val

structure Admitted (layout : Layout) : Prop where
  plane : layout.plane.val = layout.nx.val * layout.ny.val
  sites : layout.sites.val = layout.nx.val * layout.ny.val * layout.nz.val
  siteBound : layout.sites.val < 2 ^ 32

theorem Admitted.fits {layout : Layout} (h : Admitted layout) :
    layout.nx.val * layout.ny.val * layout.nz.val ≤ Usize.max := by
  rw [← h.sites]
  scalar_tac

abbrev denseIndex {layout : Layout} (h : Admitted layout) : Site layout ≃ Fin layout.sites.val :=
  (index layout).trans (finCongr h.sites.symm)

/-- The extracted indices agree with forward and backward Cartesian coordinate shifts. -/
theorem site_neighbors_spec {layout : Layout} (h : Admitted layout) (q : Site layout) (i : Usize)
    (hi : i.val = (index layout q).val) :
    ∃ back ahead : Row Usize, site_neighbors layout i = ok (back, ahead) ∧
      (∀ j, (component back j).val =
        (index layout ((axisWrap layout.nx.val layout.ny.val layout.nz.val j).symm q)).val) ∧
      (∀ j, (component ahead j).val =
        (index layout (axisWrap layout.nx.val layout.ny.val layout.nz.val j q)).val) := by
  have shift := HallReplayLayout.neighbors_cartesian
    layout.nx.val layout.ny.val layout.nz.val h.fits
  obtain ⟨xm, xp, runX, valXm, valXp⟩ := shift 0 q i layout.nx 1#usize hi rfl rfl
  obtain ⟨ym, yp, runY, valYm, valYp⟩ := shift 1 q i layout.ny layout.nx hi rfl rfl
  obtain ⟨zm, zp, runZ, valZm, valZp⟩ := shift 2 q i layout.nz layout.plane hi rfl h.plane
  change neighbors i layout.nx 1#usize = ok (xm, xp) at runX
  change neighbors i layout.ny layout.nx = ok (ym, yp) at runY
  change neighbors i layout.nz layout.plane = ok (zm, zp) at runZ
  refine ⟨wordRow xm ym zm, wordRow xp yp zp, ?_, ?_, ?_⟩
  · simp only [site_neighbors, runX, runY, runZ, bind_tc_ok, uncurry_apply_pair, wordRow]
  · intro j
    fin_cases j <;> assumption
  · intro j
    fin_cases j <;> assumption

/-- Each admitted slice row encodes its anchored native value and satisfies its bound. -/
structure RowsAt {layout : Layout} {α β : Type} (rows : Slice α) (decode : α → β)
    (bounded : α → Prop) (field : Site layout → β) : Prop where
  length : rows.length = layout.nx.val * layout.ny.val * layout.nz.val
  pointwise : ∀ q, ∃ r, rows.val[(index layout q).val]? = some r ∧
    decode r = field q ∧ bounded r

theorem RowsAt.read {layout : Layout} {α β : Type} {rows : Slice α} {decode : α → β}
    {bounded : α → Prop} {field : Site layout → β} (h : RowsAt rows decode bounded field)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val) :
    ∃ r, rows.index_usize i = ok r ∧ decode r = field q ∧ bounded r := by
  obtain ⟨r, found, value, bound⟩ := h.pointwise q
  exact ⟨r, by simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hi, found], value, bound⟩

def inputField {layout : Layout} {α β : Type} (h : Admitted layout) (rows : Slice α)
    (size : rows.length = layout.sites.val) (decode : α → β) : Site layout → β :=
  fun q ↦ decode (rows.val[(index layout q).val]'(by
    change (index layout q).val < rows.length
    rw [size, h.sites]
    exact (index layout q).isLt))

theorem input_rows {layout : Layout} {α β : Type} (h : Admitted layout)
    (rows : Slice α) (size : rows.length = layout.sites.val) (decode : α → β)
    (bounded : α → Prop) (bound : ∀ r, bounded r) :
    RowsAt rows decode bounded (inputField h rows size decode) := by
  refine ⟨size.trans h.sites, fun q ↦ ?_⟩
  have inside : (index layout q).val < rows.length := by
    rw [size, h.sites]
    exact (index layout q).isLt
  exact ⟨_, List.getElem?_eq_getElem inside, rfl, bound _⟩

theorem successor (i endAt : Usize) (inside : i.val < endAt.val) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  have fits : i.val + 1 ≤ Usize.max := by
    have bound : endAt.val ≤ Usize.max := by scalar_tac
    omega
  exact spec_imp_exists (Usize.add_spec fits)

end Mhd.NativeCtReplay
