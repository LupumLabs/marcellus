import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceChart
import Max.Hypotheses.PolyMax.Scratch.SignSpread.PhysicalSheet

/-! # Signed physical trace certificate at every ordinary charge fold

The ball is fixed while the charge varies. Its whole positive-sheet fiber
corresponds to the real roots of a degree-two quotient, with sign selected
by the fixed-charge cubic in the actual kernel and the radial response.
No genericity of other sites is needed. The quantifiers supply no uniform
radius or common charge neighborhood across a family of events.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TracePhysical

open Electrostatics Challenge Folds Set Filter Topology Prepared

set_option autoImplicit false
noncomputable section


open FoldHeight FoldParameter FoldAcceleration FoldDetRate TraceSignature

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u b : ℝ}

def sheet (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (s R : ℝ) (x : Space) :=
  {y | y ∈ Metric.ball x R ∧
    ∃! w, PhysicalSheet.Positive p (line p q i s).2 y w}

theorem near (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) (i : Fin n) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ s, sheet p q i s R x = TraceChart.fiber (force (line p q i)) s R x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
    eventually_all.mpr fun j => continuousAt_id.eventually_ne (off j)
  obtain ⟨d,hd,w⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with R hR
  intro s
  ext y
  simp only [sheet,TraceChart.fiber,mem_setOf_eq,PhysicalSheet.unique]
  refine and_congr_right fun hy => ?_
  have away : ∀ j, y ≠ p j := w (Metric.ball_subset_ball hR.le hy)
  simp only [force,line,Generic.sites,Equilibrium]
  exact and_iff_right away

theorem model (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v)
    (orient : b * radial p i x v * cubic p (line p q i u).2 x v < 0) :
    ∃ code : X → ℝ, ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 u,
      BijOn (fun y => code (s,y)) (sheet p q i s R x) (realRoots (b*(s-u))) := by
  obtain ⟨A,γ,c⟩ := chart crit fold
  have h := acceleration crit c
  have up : 0 < b * (acc γ (A (u,x))).1 := by
    apply pos_of_mul_pos_left _ (sq_nonneg (radial p i x v))
    rw [eq_neg_of_add_eq_zero_right h] at orient
    exact (neg_pos.mpr orient).trans_eq (by ring)
  obtain ⟨code,k⟩ := TraceChart.normal c up
  have off : ∀ j, x ≠ p j := by simpa only [line,Generic.sites] using crit.root.1
  refine ⟨code,?_⟩
  filter_upwards [near off q i,k] with R e t
  exact t.mono fun s a => by rwa [e s]

theorem count (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v)
    (orient : b * radial p i x v * cubic p (line p q i u).2 x v < 0) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 u,
      let t := b*(s-u)
      (sheet p q i s R x).encard + sigNeg (form t) = sigPos (form t) ∧
      (sheet p q i s R x).encard = if 0 < t then 2 else if t < 0 then 0 else 1 := by
  obtain ⟨code,h⟩ := model crit fold orient
  filter_upwards [h] with R k
  filter_upwards [k] with s e
  rw [encard_congr (e.equiv _)]
  exact ⟨counts _,roots _⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TracePhysical
