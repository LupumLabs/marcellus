import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinTurn

/-! # Both original starts really arrive at the recorded fold

The whole incoming graph is pole-free and regular until the turned
point. Connectedness puts it in the component specified by the start.
No selection of a different branch at an intermediate time is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinReach

open Electrostatics TwinSites TwinRows TwinLayout TwinAway TwinField TwinTurn
open TwinSpectrum TwinRegular TwinWindow TwinChoice EndMap TwinHill ReplaySites Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {g : Fin m} {j : Fin k} {δ ε a b r τ z u : ℝ} {S : Set ℝ}

theorem continuous (h : TwinBox.Safe g j (δ,ε,u)) :
    ContinuousAt (clock g j δ ε) u := by
  have c := (time_smooth h).continuousAt
  exact continuous_projIcc.continuousAt.comp (f := graph g j δ ε) c

theorem half (w : Ready m k τ r ε δ) (p : Peak (graph g j δ ε) r z)
    (h : graph g j δ ε a = 0) (start : a ∈ S) (cl : z ∈ closure S) (conn : IsPreconnected S)
    (seg : ∀ x ∈ S, x ∈ Icc (-r) r ∧ 0 ≤ graph g j δ ε x ∧ x ≠ z) :
    Ends (sites m k δ) (charges m k δ ε) (key m j) (along g δ a)
      (clock g j δ ε z) (along g δ z) := by
  have c (x) (hx : x ∈ Icc (-r) r) := continuous (safe w g j hx)
  refine TwinConnect.arrive start (TwinTurn.zero h) cl conn
    (fun x hx => (c x (seg x hx).1).continuousWithinAt) (c z p.mem) ?_ ?_ (record w p).event
  · unfold along location point
    fun_prop
  intro x hx
  obtain ⟨inside,lo,ne⟩ := seg x hx
  have sm := safe w g j inside
  refine regular (room w g j inside) sm (value lo sm.early) ?_
  intro eq
  exact ne (p.down.injOn inside p.mem (eq.trans p.flat.symm))

theorem both (w : Ready m k τ r ε δ) (p : Peak (graph g j δ ε) r z)
    (q : Pair (graph g j δ ε) r a b) :
    Ends (sites m k δ) (charges m k δ ε) (key m j) (along g δ a)
      (clock g j δ ε z) (along g δ z) ∧
    Ends (sites m k δ) (charges m k δ ε) (key m j) (along g δ b)
      (clock g j δ ε z) (along g δ z) := by
  obtain ⟨lo,hi⟩ := p.middle (w.signs g j) q
  constructor
  · refine half w p q.first (show a ∈ Ico a z from ⟨le_rfl,lo⟩) ?_ isPreconnected_Ico ?_
    · rw [closure_Ico lo.ne]
      exact ⟨lo.le,le_rfl⟩
    intro x hx
    have l := q.left.1.trans hx.1
    have e := p.rising.monotoneOn ⟨q.left.1,lo.le⟩ ⟨l,hx.2.le⟩ hx.1
    exact ⟨⟨l,hx.2.le.trans p.mem.2⟩,q.first.ge.trans e,hx.2.ne⟩
  refine half w p q.last (show b ∈ Ioc z b from ⟨hi,le_rfl⟩) ?_ isPreconnected_Ioc ?_
  · rw [closure_Ioc hi.ne]
    exact ⟨le_rfl,hi.le⟩
  intro x hx
  have l := hx.2.trans q.right.2
  have e := p.falling.antitoneOn ⟨hx.1.le,l⟩ ⟨hi.le,q.right.2⟩ hx.2
  exact ⟨⟨p.mem.1.trans hx.1.le,l⟩,q.last.ge.trans e,hx.1.ne'⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinReach
