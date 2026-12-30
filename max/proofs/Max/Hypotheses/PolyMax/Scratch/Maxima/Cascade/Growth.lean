import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Retain

/-! # Increasing all the selected counts at once

The positive transverse vector e is fixed in the site plane. Inserting
at a small saddle above the marked line adds a positive label on that
side and increases all three lower bounds by one. In particular, the
increase in the planar bound takes place on the original side.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Growth

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Split Retain
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}
variable {v e : Space} {r : ℕ}

private theorem move (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c : ℝ) :
    Tendsto (path p q s a c) (𝓝[>] 0) (𝓝 (Scale.insert p s a 0,load q c 0)) :=
  ((continuity p q s a c).tendsto 0).mono_left nhdsWithin_le_nhds

theorem high (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0)
    (h : Saddle p q s) (hs : 0 < ⟪e,s⟫) (axis : ⟪v,a⟫ = 0)
    (g : Plenty r (High p q v e))
    (born : ∀ U ∈ 𝓝 s, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ x ∈ U, Peak.Maximum (Scale.insert p s a t) (load q c t) v 0 x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Plenty (r+1) (High (Scale.insert p s a t) (load q c t) v e) := by
  obtain ⟨X,inj,all⟩ := g
  have gs := fun i => of_maximum unit flat (all i).2
  obtain ⟨U,mem,dis⟩ := separate h gs
  have pl := Birth.level flat (in_plane flat h.1 h.2.1) axis
  have mx (i : Fin r) :
      Peak.Maximum (Scale.insert p s a 0) (load q c 0) v 0 (X i) := by
    obtain ⟨root,eq⟩ := old h (gs i) a c
    have mass := ((maximum_iff unit flat).mp (all i).2).2.1
    exact (maximum_iff unit (pl 0)).mpr ⟨mem_iff.mp root.1.1,eq.trans_lt mass,root.2⟩
  let V := {x : Space | 0 < ⟪e,x⟫}
  have op : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have good := (move p q s a c).eventually (Stable.retain (U := fun _ => Uᶜ ∩ V)
    unit (pl 0) inj mx (fun i => inter_mem (dis i) (op.mem_nhds (all i).1)))
  filter_upwards [good,born (U ∩ V) (inter_mem mem (op.mem_nhds hs))] with t rest new
  obtain ⟨x,⟨inside,above⟩,m⟩ := new
  obtain ⟨Y,j,k⟩ := rest (pl t)
  exact create (U := U) ⟨x,inside,above,m⟩
    ⟨Y,j,fun i => ⟨(k i).1.1,(k i).1.2,(k i).2⟩⟩

theorem sky (flat : ∀ i, ⟪v,p i⟫ = 0) (h : Saddle p q s) (axis : ⟪v,a⟫ = 0)
    (g : Plenty r (Sky p q v))
    (born : ∀ U ∈ 𝓝 s, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ y ∈ U, Sky (Scale.insert p s a t) (load q c t) v y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Plenty (r+1) (Sky (Scale.insert p s a t) (load q c t) v) := by
  obtain ⟨X,inj,all⟩ := g
  obtain ⟨U,mem,dis⟩ := separate h (fun i => (all i).2)
  have gs (i : Fin r) : Sky (Scale.insert p s a 0) (load q c 0) v (X i) :=
    ⟨(all i).1,(old h (all i).2 a c).1⟩
  have keep := (move p q s a c).eventually (sky_retain inj gs dis)
  filter_upwards [keep,born U mem] with t rest new
  exact create new (rest (Birth.level flat (in_plane flat h.1 h.2.1) axis t))

structure Stock (p : Fin n → Space) (q : Fin n → ℝ) (v e : Space) (r : ℕ) : Prop where
  top : Plenty (r+1) (High p q v e)
  plus : Plenty r (Sky p q v)
  minus : Plenty r (Sky p q (-v))
  next : ∃ s, 0 < ⟪e,s⟫ ∧ Saddle p q s

theorem grow (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0) (g : Stock p q v e r) :
    ∃ s a c, Saddle p q s ∧ ⟪v,a⟫ = 0 ∧ 0 < c ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < ⟪e,point s t a⟫ ∧ Stock (Scale.insert p s a t) (load q c t) v e (r+1) := by
  obtain ⟨s,hs,h⟩ := g.next
  obtain ⟨a,c,axis,pos,born⟩ := Step.simultaneous unit flat h
  refine ⟨s,a,c,h,axis,pos,?_⟩
  have up := high (c := c) unit flat h hs axis g.top
    (fun U m => (born U m).mono fun _ t => t.2.planar)
  have upper := sky (c := c) flat h axis g.plus
    (fun U m => (born U m).mono fun _ t => t.2.upper)
  have lower := sky (c := c) (v := -v) (a := a) (fun i => by simp [flat i]) h
    (by simp [axis]) g.minus (fun U m => (born U m).mono fun _ t => by
      simpa [Sky] using t.2.lower)
  have nb : {x : Space | 0 < ⟪e,x⟫} ∈ 𝓝 s :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun x => ⟪e,x⟫))).mem_nhds hs
  filter_upwards [up,upper,lower,born _ nb] with t mx plus minus inc
  exact ⟨inc.1,mx,plus,minus,inc.2.again⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Growth
