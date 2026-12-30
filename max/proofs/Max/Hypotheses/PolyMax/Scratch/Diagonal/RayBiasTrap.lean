import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasBarrier

/-! # Keeping an actual regular start inside a time-position ball

If a compact positive hemisphere contains no solution, the connected
component from the origin cannot cross it. The truncation at bias one
is unreachable on this component. Thus the origin reaches a critical
position inside the closed ball and at strictly positive bias.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasTrap

open Electrostatics SignSpread.FoldParameter Level RayChart RayEnd RayCount
open RayBiasCurve RayDirection Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {v : Space} {r : ℝ}

def shell (r : ℝ) := sphere (0:X) r ∩ {y | 0 ≤ y.1}

def blocked (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (r : ℝ) :=
  ∀ y ∈ shell r, force p q v y ≠ 0

def lift (w : unitInterval × Space) : X := (w.1,w.2)

theorem cont : Continuous lift := by unfold lift; fun_prop

theorem bound (a : locus p q (path v 1)) (init : lift a.val = 0) (small : 0 < r)
    (wall : blocked p q v r) : closure (arc a) ⊆ {x | ‖lift x‖ ≤ r} := by
  apply closure_minimal _ (isClosed_le cont.norm continuous_const)
  rintro _ ⟨b,hb,rfl⟩
  change ‖lift b.val‖ ≤ r
  by_contra! large
  have low : ‖lift a.val‖ ≤ r := by rw [init,norm_zero]; exact small.le
  obtain ⟨c,_,hc⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent hb (cont.norm.comp continuous_subtype_val).continuousOn
    (show r ∈ Icc ‖lift a.val‖ ‖lift b.val‖ from ⟨low,large.le⟩)
  have edge : lift c.val ∈ shell r := by
    refine ⟨?_,unitInterval.nonneg _⟩
    rwa [mem_sphere,dist_zero_right]
  apply wall _ edge
  exact sub_eq_zero.mpr (by simpa [lift,path,time,point] using (reg c).value)

theorem reach (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (j : Fin m) (start : z j = 0) (live : v ≠ 0)
    (small : 0 < r) (short : r < 1) (wall : blocked p q v r) :
    ∃ x, Accessible v s x ∧ ‖x‖ ≤ r := by
  let a := starts (path v 1) (sample v 1 s) j
  have init : lift a.val = 0 := Prod.ext rfl start
  have cap := bound a init small wall
  have low {w : unitInterval × Space} (h : w ∈ closure (arc a)) :
      w.1 < 1 ∧ ‖w.2‖ ≤ r := by
    have le : ‖lift w‖ ≤ r := cap h
    rw [Prod.norm_def,max_le_iff] at le
    have up : (w.1:ℝ) < 1 := by
      apply lt_of_le_of_lt _ short
      simpa [lift,Real.norm_eq_abs,abs_of_nonneg (unitInterval.nonneg _)] using le.1
    exact ⟨up,le.2⟩
  have cv := (line live zero_lt_one).cont
  have fail : ¬ IsCompact (arc a) := by
    intro compact
    obtain ⟨b,hb,eq⟩ := top cv (show time a = 0 from rfl) compact
    have inside : b.val ∈ arc a := ⟨b,hb,rfl⟩
    exact (low (subset_closure inside)).1.ne eq
  obtain ⟨t,x,hit⟩ := (RayZero.lost_iff hp hq cv (RayDirection.live live zero_lt_one)
    (show time a = 0 from rfl)).mp fail
  have pos : (0:unitInterval) < t := by
    change (0:unitInterval) ∈ Iio t
    rw [← RayTerminal.times cv (show time a = 0 from rfl) hit]
    exact ⟨a,mem_connectedComponent,rfl⟩
  have out := low hit.2.2
  exact ⟨x,⟨1,zero_lt_one,j,t,⟨pos,out.1⟩,hit⟩,out.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasTrap
