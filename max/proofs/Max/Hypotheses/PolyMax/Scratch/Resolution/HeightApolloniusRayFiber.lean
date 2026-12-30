import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayChart

/-! # Isolation or a whole arc of singular positions

A transverse critical observation on the open positive ray is either
isolated even on the full target line, or all nearby observations on
that line are singular. In the latter case the positive ray already
contains an analytic arc of distinct singular preimages through the
given position. No simple-fold or finiteness premise is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayFiber

open Electrostatics Diagonal Diagonal.RayDirection Diagonal.RayTransverse
open HeightApolloniusRayChart Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {k : Fin 3}

def Isolated (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :=
  Critical p q c x ∧
    ∀ᶠ y in 𝓝 x, Parallel c (field p q y) → RayStrata.det p q y = 0 → y = x

def Sheet (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :=
  (∀ᶠ y in 𝓝 x, Parallel c (field p q y) → RayStrata.det p q y = 0) ∧
  ∃ (t : ℝ) (f : ℝ → Space) (g : Space → ℝ), AnalyticAt ℝ f t ∧ f t = x ∧
    ∀ᶠ s in 𝓝 t, Critical p q c (f s) ∧ g (f s) = s

theorem nearby (h : Critical p q c x) (nz : c k ≠ 0) :
    ∀ᶠ y in 𝓝 x, Parallel c (field p q y) → RayStrata.det p q y = 0 → Critical p q c y := by
  have off : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (h.1.1 i)
  obtain ⟨r,pos,eq⟩ := h.2
  have hp : 0 < code c k (field p q x) := by rw [eq,axis nz]; exact pos
  have cs := (continuous c k).continuousAt.comp (x := x)
    (analyticAt_field h.1.1 q).continuousAt
  filter_upwards [off,cs.eventually (lt_mem_nhds hp)] with y hy high par sing
  exact ⟨⟨hy,sing⟩,_,high,(restore nz par).symm⟩

theorem dichotomy (h : Critical p q c x) (ne : c ≠ 0) (tr : Transverse p q c x) :
    Isolated p q c x ∨ Sheet p q c x := by
  obtain ⟨k,nz⟩ := pick ne
  obtain ⟨e,src,back,row⟩ := HeightApolloniusRayChart.chart h.1.1 tr
  let g := code c k ∘ e
  let t := g x
  let f := fun s : ℝ => e.symm (s • c)
  have a : t • c = e x := by
    obtain ⟨r,_,eq⟩ := h.2
    exact restore nz ((row x).mpr ⟨r,eq⟩)
  have base : f t = x := (congrArg e.symm a).trans (e.left_inv src)
  have af : AnalyticAt ℝ f t := by
    have lift : AnalyticAt ℝ (fun s : ℝ => s • c) t :=
      (contDiffAt_id.smul contDiffAt_const).analyticAt
    exact (show AnalyticAt ℝ (e.symm : Space → Space) (t • c) from a.symm ▸ back).comp
      (f := fun s : ℝ => s • c) lift
  have cg : ContinuousAt g x := (continuous c k).continuousAt.comp (e.continuousAt src)
  have view : ∀ᶠ y in 𝓝 x, Parallel c (field p q y) → f (g y) = y := by
    filter_upwards [e.open_source.mem_nhds src] with y hy par
    exact (congrArg e.symm (restore nz ((row y).mpr par))).trans (e.left_inv hy)
  have an : AnalyticAt ℝ (RayStrata.det p q ∘ f) t :=
    (show AnalyticAt ℝ (RayStrata.det p q) (f t) by rw [base]; exact RayStrata.analytic h.1.1 q
      ).comp af
  rcases an.eventually_eq_zero_or_eventually_ne_zero with many|few
  · right
    have ht : t • c ∈ e.target := a.symm ▸ e.map_source src
    have tend : Tendsto f (𝓝 t) (𝓝 x) := by rw [← base]; exact af.continuousAt
    have ct : ContinuousAt (fun s : ℝ => s • c) t := continuousAt_id.smul continuousAt_const
    refine ⟨?_,t,f,g,af,base,?_⟩
    · filter_upwards [view,cg.eventually many] with y eq zero par
      exact (congrArg (RayStrata.det p q) (eq par)).symm.trans zero
    filter_upwards [ct.eventually (e.open_target.mem_nhds ht),many,
      tend.eventually (nearby h nz)] with s hs zero near
    have eq : e (f s) = s • c := e.right_inv hs
    exact ⟨near ((row _).mp ⟨s,eq⟩) zero,(congrArg (code c k) eq).trans (axis nz s)⟩
  left
  refine ⟨h,?_⟩
  filter_upwards [view,cg.eventually (eventually_nhdsWithin_iff.mp few)] with y eq diff par zero
  have same : g y = t := by
    by_contra ne
    exact diff ne ((congrArg (RayStrata.det p q) (eq par)).trans zero)
  exact (eq par).symm.trans ((congrArg f same).trans base)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayFiber
