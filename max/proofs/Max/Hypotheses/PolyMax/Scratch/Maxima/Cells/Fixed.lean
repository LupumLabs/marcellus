import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cell
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Envelope

/-! # The maximum of the section as a function of its centre

For each upper centre take the nondegenerate maximum in its open cell,
when one exists. Uniqueness on the whole cell allows the local implicit
functions to agree. The domain is open and the resulting map is C¹ there.
Its fixed points are exactly the stationary points with negative definite
shifted Hessian. Physical maxima are among them.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Fixed

open Chart Plane Contact Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x z w : Param}

/-- The graph records existence on the correct sheet and strict Hessian sign. -/
def Graph (p : Fin n → Space) (q : Fin n → ℝ) (x z : Param) : Prop :=
  0 < x.2 ∧ z ∈ Cell.cell p x ∧ Local.NondegenerateLocalMax (osc p q x) z

def domain (p : Fin n → Space) (q : Fin n → ℝ) : Set Param := {x | ∃ z, Graph p q x z}

/-- Outside the domain the value is a dummy. All theorems about this map
supply an existence hypothesis or exhibit a member of the graph. -/
def peak (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) : Param := by
  classical
  exact if h : ∃ z, Graph p q x z then h.choose else 0

theorem unique (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hz : Graph p q x z) (hw : w ∈ Cell.cell p x) (mw : IsLocalMax (osc p q x) w) :
    z = w := by
  apply u_inj hz.2.1.1 hw.1
  exact Cone.unique (Section.weights_nonneg hp hq) (Cell.regular hz.1 hz.2.1)
    (Cell.regular hz.1 hw)
    (in_chart hz.2.1.1 (smooth q hz.2.1.2) hz.2.2 (Cell.osc_eq hp q hz.1))
    (Cell.chart_max hp hz.1 hw (mw.on _))

theorem graph_peak (hx : x ∈ domain p q) : Graph p q x (peak p q x) := by
  change ∃ z, Graph p q x z at hx
  rw [peak, dif_pos hx]
  exact hx.choose_spec

theorem peak_eq (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hz : Graph p q x z) : peak p q x = z :=
  unique hp hq (graph_peak ⟨z, hz⟩) hz.2.1 hz.2.2.1

def family (p : Fin n → Space) (q : Fin n → ℝ) (t : Param × Param) : ℝ :=
  osc p q t.1 t.2

theorem varying_rad (P : Space) (hx : 0 < x.2) (z : Param) :
    ContDiffAt ℝ 2 (fun t : Param × Param =>
      rad (flat P) t.1 (P 1 / t.1.2) t.2) (x, z) := by
  unfold rad normSq
  fun_prop (disch := exact hx.ne')

theorem varying (q : Fin n → ℝ) (hx : 0 < x.2) (hz : z ∈ Cell.cell p x) :
    ContDiffAt ℝ 2 (family p q) (x, z) := by
  unfold family osc model
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
    (((varying_rad (p i) hx z).sqrt (hz.2 i).ne').inv (Real.sqrt_pos.mpr (hz.2 i)).ne')

theorem persist (hz : Graph p q x z) :
    ∃ u : Param → Param, u x = z ∧ ContDiffAt ℝ 1 u x ∧ ∀ᶠ s in 𝓝 x, Graph p q s (u s) := by
  obtain ⟨u, e, hu, he⟩ := Envelope.persist (varying q hz.1 hz.2.1) hz.2.2
  refine ⟨u, e, hu, ?_⟩
  have ht : Tendsto (fun y => (y, u y)) (𝓝 x) (𝓝 (x, z)) := by
    rw [← e]
    exact tendsto_id.prodMk_nhds hu.continuousAt.tendsto
  have hr : ∀ᶠ s in 𝓝 x, Contact.regular p s (change p s) (u s) :=
    eventually_all.mpr fun i => ht.eventually
      ((varying_rad (p i) hz.1 z).continuousAt.eventually (lt_mem_nhds (hz.2.1.2 i)))
  have up : 0 < (u x).2 := e.symm ▸ hz.2.1.1
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz.1),
    hu.continuousAt.snd.eventually (lt_mem_nhds up), hr, he] with s h₁ h₂ h₃ h₄
  exact ⟨h₁, ⟨h₂, h₃⟩, h₄⟩

theorem isOpen_domain (p : Fin n → Space) (q : Fin n → ℝ) : IsOpen (domain p q) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z, hz⟩
  obtain ⟨u, _, _, near⟩ := persist hz
  exact near.mono fun s hs => ⟨u s, hs⟩

theorem smooth_peak (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : x ∈ domain p q) : ContDiffAt ℝ 1 (peak p q) x := by
  obtain ⟨u, _, hu, near⟩ := persist (graph_peak hx)
  exact hu.congr_of_eventuallyEq (near.mono fun _ hs => peak_eq hp hq hs)

theorem fixed_iff (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ Set.range p) (hy : 0 < x.2) :
    x ∈ domain p q ∧ peak p q x = x ↔
      fderiv ℝ (physical p q) x = 0 ∧
        ∀ v ≠ 0, Local.hess (physical p q) x v v + lap (physical p q) x * normSq v < 0 := by
  rw [← osc_iff hp.plane hx hy]
  constructor
  · rintro ⟨h, e⟩
    have g := graph_peak h
    rw [e] at g
    exact g.2.2
  intro mx
  have g : Graph p q x x := ⟨hy, Cell.self_mem hp.plane hx hy, mx⟩
  exact ⟨⟨x, g⟩, peak_eq hp hq g⟩

theorem of_maximum (hp : ∀ i, p i 2 = 0) (hx : snap x ∉ Set.range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (physical p q) x) : Graph p q x x :=
  ⟨hy, Cell.self_mem hp hx hy, osculating_maximum hp hx hy mx⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Fixed
