import Max.Hypotheses.PolyMax.Scratch.SignSpread.Exit
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Graph

/-! # From local uniqueness in exit coordinates to an initial count

An observation G approaches zero at a possible exit. It is continuous
on the regular space and identifies a point when time is also given.
It suffices that nearby observations belong to one graph, continuous
at the limiting time. This yields a barrier on an entire time band,
so several starting points cannot contribute the same limit.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Window

open Set Topology Filter Electrostatics

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → unitInterval}
  {G : X → Space} {t : unitInterval} {x y : X}

def Touch (f : X → unitInterval) (G : X → Space) (x : X) (t : unitInterval) : Prop :=
  (t,(0 : Space)) ∈ closure ((fun z => (f z,G z)) '' connectedComponent x)

def Single (f : X → unitInterval) (G : X → Space) (t : unitInterval) : Prop :=
  ∃ g : unitInterval → Space, g t = 0 ∧ ContinuousAt g t ∧
    ∀ᶠ z in 𝓝 (t,(0 : Space)), ∀ a, f a = z.1 → G a = z.2 → z.2 = g z.1

omit [TopologicalSpace X] [T2Space X] in
theorem implicit {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {F : P → Space → Space} {a : unitInterval → P}
    (ca : ContinuousAt a t) (smooth : ContDiffAt ℝ 1 (Function.uncurry F) (a t,0))
    (zero : F (a t) 0 = 0) (bij : Function.Bijective (fderiv ℝ (F (a t)) 0))
    (eq : ∀ᶠ y in 𝓝 (0:Space), ∀ u, G u = y → F (a (f u)) y = 0) : Single f G t := by
  obtain ⟨g,base,cg,_,uniq⟩ := JetPersistence.persistence_unique_at smooth zero bij
  refine ⟨g ∘ a,base,cg.comp ca,?_⟩
  have c : ContinuousAt (fun z : unitInterval × Space => (a z.1,z.2)) (t,0) :=
    (ca.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  filter_upwards [c.eventually uniq,continuousAt_snd.eventually eq] with z h e
  intro u hu vu
  exact (h.mp (by simpa only [← hu] using e u vu)).symm

theorem interval {U : Set unitInterval} (h : U ∈ 𝓝 t) :
    ∃ V ∈ 𝓝 t, OrdConnected V ∧ V ⊆ U := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,Metric.ball_mem_nhds t pos,?_,sub⟩
  constructor
  intro a ha b hb c hc
  change ((a : ℝ) ≤ (c : ℝ)) ∧ ((c : ℝ) ≤ (b : ℝ)) at hc
  have ha' : |(a : ℝ)-(t : ℝ)| < r := by rw [← Real.dist_eq]; exact ha
  have hb' : |(b : ℝ)-(t : ℝ)| < r := by rw [← Real.dist_eq]; exact hb
  change dist (c : ℝ) (t : ℝ) < r
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [abs_lt.mp ha',abs_lt.mp hb']

omit [T2Space X] in
theorem region (cg : Continuous G) (inj : ∀ x y, f x = f y → G x = G y → x = y)
    (h : Single f G t) :
    ∃ V ∈ 𝓝 t, ∃ R : ℝ, 0 < R ∧ Exit.Unique f V (fun x => ‖G x‖) R := by
  obtain ⟨g,zero,cont,near⟩ := h
  obtain ⟨U,u,W,w,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨R,pos,bd⟩ := Metric.mem_nhds_iff.mp w
  have small : ∀ᶠ s in 𝓝 t, ‖g s‖ < R/2 :=
    cont.norm.eventually (gt_mem_nhds (by change ‖g t‖ < _; rw [zero,norm_zero]; positivity))
  obtain ⟨V,v,iv,ok⟩ := interval (inter_mem u small)
  have hit (x : X) (hx : f x ∈ V) (le : ‖G x‖ ≤ R/2) : G x = g (f x) := by
    have inside : G x ∈ W := bd (by rw [Metric.mem_ball,dist_zero_right]; linarith)
    exact sub (show (f x,G x) ∈ U ×ˢ W from ⟨(ok hx).1,inside⟩) x rfl rfl
  refine ⟨V,v,R/2,by positivity,iv,cg.norm,?_,?_⟩
  · intro x hx eq
    exact (show ‖g (f x)‖ < R/2 from (ok hx).2).ne (by rw [← hit x hx eq.le,eq])
  intro x y hx e sx sy
  exact inj x y e ((hit x hx sx.le).trans
    ((congrArg g e).trans (hit y (e ▸ hx) sy.le).symm))

omit [T2Space X] in
theorem enters {V : Set unitInterval} {R : ℝ} (v : V ∈ 𝓝 t) (pos : 0 < R)
    (h : Touch f G x t) : Exit.Reaches f V (fun z => ‖G z‖) R x := by
  have near : V ×ˢ Metric.ball (0:Space) R ∈ 𝓝 (t,(0:Space)) :=
    prod_mem_nhds v (Metric.ball_mem_nhds _ pos)
  obtain ⟨_,⟨a,ha,rfl⟩,i,j⟩ := ((mem_closure_iff_frequently.mp h).and_eventually near).exists
  exact ⟨a,ha,i,by simpa using j⟩

theorem one (map : IsLocalHomeomorph f) (cg : Continuous G)
    (inj : ∀ x y, f x = f y → G x = G y → x = y) (h : Single f G t)
    (zero : f x = 0) (start : f y = 0) (a : Touch f G x t) (b : Touch f G y t) : x = y := by
  obtain ⟨_,v,_,pos,gate⟩ := region cg inj h
  exact Exit.one map gate zero start (enters v pos a) (enters v pos b)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Window
