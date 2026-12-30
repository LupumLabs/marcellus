import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySign

/-! # Continuation to the common singular point

Parametrize the curve by position, so no inverse of the scalar charge
function is needed at its minimum. A connected half-interval of regular
solutions belongs to the arc of its initial root. The endpoint is in
that very arc's closure, with the exact time of the physical reversal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayReach

open Set Filter Topology Electrostatics ReplaySites ReplayAxis Component Graph EndMap

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

variable {s u : ℝ} {S : Set ℝ}

def time (u s : ℝ) : unitInterval := projIcc 0 1 zero_le_one ((u-demand s)/(2*u))

theorem value (pos : 0 < u) (lo : 1 ≤ demand s) (hi : demand s ≤ u) :
    (time u s : ℝ) = (u-demand s)/(2*u) := by
  have a : (u-demand s)/(2*u) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hi) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 2*u)).mpr (by linarith)⟩
  rw [time,projIcc_of_mem zero_le_one a]

theorem changed (pos : 0 < u) (lo : 1 ≤ demand s) (hi : demand s ≤ u) :
    Transport.move (q u) 0 (time u s) = q (demand s) := by
  rw [move,value pos lo hi]
  congr 1
  field_simp
  ring

theorem center_event (big : 1 < u) : FoldWindow.Event p (q u) 0 (time u 0) (point 0) := by
  have z := ReplaySites.near.self_of_nhds
  unfold FoldWindow.Event
  rw [changed (by linarith : 0 < u) center.1.ge (center.1.le.trans big.le)]
  refine ⟨root z,fun reg => ?_⟩
  have eq : jacobian p (q (demand 0)) (point 0) axis = 0 := by
    rw [derivative z,center.1,center.2.1]
    ext j
    fin_cases j <;> norm_num [axis,point]
  have mono := reg.2.1
  rw [fderiv_field (off z)] at mono
  have h := mono (eq.trans (map_zero _).symm)
  have hz := congrArg (fun v : Space => v 0) h
  norm_num [axis,point] at hz

theorem reaches (big : 1 < u) (start : demand s = u) (hs : s ∈ S)
    (cl : 0 ∈ closure S) (conn : IsPreconnected S) (cd : ContinuousOn demand S)
    (reg : ∀ a ∈ S, Nondegenerate p (q (demand a)) (point a))
    (range : ∀ a ∈ S, 1 ≤ demand a ∧ demand a ≤ u) :
    Ends p (q u) 0 (point s) (time u 0) (point 0) := by
  have hu : 0 < u := by linarith
  have init : Nondegenerate p (q u) (point s) := start ▸ reg s hs
  have begin : time u s = 0 := Subtype.ext (by
    rw [value hu (range s hs).1 (range s hs).2,start,sub_self,zero_div]
    rfl)
  let f (a : ℝ) := (time u a,point a)
  have cp : Continuous point := by
    simp only [funext vector]
    fun_prop
  have cont : ContinuousOn f S :=
    (continuous_projIcc.comp_continuousOn
      ((continuousOn_const.sub cd).div_const (2*u))).prodMk cp.continuousOn
  have mem : ((0:unitInterval),point s) ∈ f '' S := ⟨s,hs,Prod.ext begin rfl⟩
  have incl : f '' S ⊆ solutions p (Transport.move (q u) 0) := by
    rintro _ ⟨a,ha,rfl⟩
    change Nondegenerate p (Transport.move (q u) 0 (time u a)) (point a)
    rw [changed hu (range a ha).1 (range a ha).2]
    exact reg a ha
  have sub := (conn.image f cont).subset_connectedComponentIn mem incl
  rw [connectedComponentIn_eq_image (incl mem)] at sub
  have cz : ContinuousAt f 0 :=
    (continuous_projIcc.continuousAt.comp
      ((continuousAt_const.sub ReplayCalculus.stationary.continuousAt).div_const (2*u))).prodMk_nhds
      cp.continuousAt
  exact ⟨center_event big,init,cz.continuousWithinAt.mem_closure cl
    (fun a ha => sub ⟨a,ha,rfl⟩)⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayReach
