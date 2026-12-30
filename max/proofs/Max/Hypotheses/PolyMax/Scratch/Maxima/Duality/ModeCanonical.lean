import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeNormalize

/-! # A fixed pair of observations

Both the failure of source separation and full corner rank survive a
change of frame sending the two observations to zero and (1,0). The only
remaining geometric choices are four source positions. Rationality of
their coordinates and of the eight distances is obtained after changing
frame, so no square root is assumed rational under a similarity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCanonical

open Jet Rank Cone Exclusion DependOpen DependGeneric DependGrid DependStable
open ModeTurn ModeNormalize ModeMatrix ModeSign Inversion Filter Topology

set_option autoImplicit false
noncomputable section

/-- The second observation. -/
def e : V := (1,0)

theorem observed {x y : V} (xy : x ≠ y) :
    move (invert (y-x)) x x = 0 ∧ move (invert (y-x)) x y = e := by
  have ne := (radius_pos (sub_ne_zero.mpr xy.symm)).ne'
  refine ⟨by simp [move],?_⟩
  let z := y-x
  have h : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := (radius_sq z).symm.trans_ne (pow_ne_zero 2 ne)
  change turn (invert z) z = e
  ext <;> simp [turn,invert,dot,DependRays.area,e,radius_sq]
  field_simp
  ring

theorem standard (no : ¬Separates) : ∃ a b, Failure a b 0 e ∧ Full a b 0 e := by
  obtain ⟨a,b,x,y,f,hf⟩ := generic_failure no
  have xy := (distinct f.opp).1
  obtain ⟨first,second⟩ := observed xy
  have hn := invert_ne (sub_ne_zero.mpr xy.symm)
  have bad := transport x hn f
  have li := full x hn f.opp hf
  rw [first,second] at bad li
  exact ⟨_,_,bad,li⟩

theorem zero_grid : Grid 0 := ⟨K.zero_mem,K.zero_mem⟩
theorem unit_grid : Grid e := ⟨K.one_mem,K.zero_mem⟩

theorem fixed (no : ¬Separates) :
    ∃ a b, Failure a b 0 e ∧ Full a b 0 e ∧ Good 0 e a ∧ Good 0 e b := by
  obtain ⟨a,b,f,li⟩ := standard no
  have freq := good_dense zero_grid unit_grid (distinct f.opp).1
  have near := f.near (o := (a,b)) (A := Prod.fst) (B := Prod.snd)
    (X := fun _ => 0) (Y := fun _ => e)
    continuousAt_fst continuousAt_snd continuousAt_const continuousAt_const
  have c : ContinuousAt (fun w : V × V => (w,((0 : V),e))) (a,b) := by fun_prop
  have open_rank := c.eventually (stable f.opp li)
  obtain ⟨w,⟨ha,hb⟩,h,k⟩ :=
    ((mem_closure_iff_frequently.mp ((freq.prod freq) (a,b))).and_eventually
      (near.and open_rank)).exists
  exact ⟨w.1,w.2,h,k,ha,hb⟩

/-- A rational position including both checked distances and avoidance of the observations. -/
def Admissible (z : V) : Prop := z ≠ 0 ∧ z ≠ e ∧ Good 0 e z

/-- The open sign question with the two observations fixed once and for all. -/
def StandardSigns : Prop :=
  ∀ a b, a ≠ b → Opposite a b 0 e → Admissible a → Admissible b →
    ∀ p : Fin 2 → V, (∀ i, Admissible (p i)) → ¬Bad (columns a b 0 e p) ModeExact.target

theorem canonical_iff : Separates ↔ StandardSigns := by
  constructor
  · intro h a b ab opp ha hb p hp
    exact sign_iff.mp h a b 0 e ab opp zero_grid unit_grid ha.2.2 hb.2.2 p hp
  intro h
  by_contra no
  obtain ⟨a,b,f,li,ha,hb⟩ := fixed no
  obtain ⟨_,ax,ay,bx,by'⟩ := distinct f.opp
  obtain ⟨p,good,bad⟩ := witness f li zero_grid unit_grid ha hb
  exact h a b f.ne f.opp ⟨ax,ay,ha⟩ ⟨bx,by',hb⟩ p good bad

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCanonical
