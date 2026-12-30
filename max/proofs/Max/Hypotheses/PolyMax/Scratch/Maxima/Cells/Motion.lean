import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Fixed

/-! # Differential of the maximum map

Differentiate the stationarity covector first on the diagonal and then on
the graph. Subtraction cancels motion of the centre. This gives the full
differential identity without calculating any mixed partials of the family.
The last formula identifies the derivative in Euclidean coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Motion

open Fixed Chart Plane Contact Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x z w : Param}

theorem away (g : Graph p q x x) : snap x ∉ Set.range p := by
  rintro ⟨i, hi⟩
  have h := g.2.1.2 i
  rw [rad_base, hi, show flat (snap x) = x from rfl, sub_self] at h
  simp [normSq] at h

theorem critical (hp : ∀ i, p i 2 = 0) (g : Graph p q x x) :
    fderiv ℝ (physical p q) x = 0 :=
  ((osc_iff hp (away g) g.1).mp g.2.2).1

theorem trace_neg (hp : ∀ i, p i 2 = 0) (g : Graph p q x x) :
    lap (physical p q) x < 0 := by
  have h := ((osc_iff hp (away g) g.1).mp g.2.2).2
  have h₁ := h (1, 0) (by simp)
  have h₂ := h (0, 1) (by simp)
  simp only [normSq, one_pow, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, mul_one] at h₁ h₂
  unfold lap at *
  linarith only [h₁, h₂]

abbrev cov (p : Fin n → Space) (q : Fin n → ℝ) := Envelope.station (family p q)

theorem diagonal (hp : ∀ i, p i 2 = 0) (g : Graph p q x x) (v : Param) :
    fderiv ℝ (cov p q) (x, x) (v, v) = fderiv ℝ (fderiv ℝ (physical p q)) x v := by
  have h := Envelope.station_smooth (varying q g.1 g.2.1)
  have he : (fun y => cov p q (y, y)) =ᶠ[𝓝 x] fderiv ℝ (physical p q) := by
    have hn := ((Set.finite_range p).isClosed.isOpen_compl).mem_nhds (away g)
    filter_upwards [(smooth_snap x).continuousAt.eventually hn] with y hy
    exact (contact hp hy q (change p y)).2
  have d := hasFDerivAt_id (𝕜 := ℝ) x
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun y => (y, y)) x (d.prodMk d)
  exact DFunLike.congr_fun (hd.fderiv.symm.trans he.fderiv_eq) v

theorem along_graph (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (g : Graph p q x x) (v : Param) :
    fderiv ℝ (cov p q) (x, x) (v, fderiv ℝ (peak p q) x v) = 0 := by
  have hd : x ∈ domain p q := ⟨x, g⟩
  have h : ContDiffAt ℝ 1 (cov p q) (x, peak p q x) := by
    rw [peak_eq hp hq g]
    exact Envelope.station_smooth (varying q g.1 g.2.1)
  have he : (fun y => cov p q (y, peak p q y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_domain p q).mem_nhds hd] with y hy
    exact (graph_peak hy).2.2.1.fderiv_eq_zero
  have dp := ((smooth_peak hp hq hd).differentiableAt one_ne_zero).hasFDerivAt
  have d := (h.differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk dp)
  have e := d.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_const_apply] at e
  have ev : fderiv ℝ (cov p q) (x, peak p q x) (v, fderiv ℝ (peak p q) x v) = 0 :=
    DFunLike.congr_fun e v
  rwa [peak_eq hp hq g] at ev

theorem frozen (g : Graph p q x x) (v : Param) :
    fderiv ℝ (cov p q) (x, x) (0, v) = fderiv ℝ (fderiv ℝ (osc p q x)) x v := by
  have h := Envelope.station_smooth (varying q g.1 g.2.1)
  have d := (hasFDerivAt_const (𝕜 := ℝ) x x).prodMk (hasFDerivAt_id x)
  exact DFunLike.congr_fun ((h.differentiableAt one_ne_zero).hasFDerivAt.comp x d).fderiv.symm v

/-- In covector form, the section Hessian times I − Dpeak equals the physical Hessian. -/
theorem displacement (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (g : Graph p q x x) (v : Param) :
    fderiv ℝ (fderiv ℝ (osc p q x)) x (v - fderiv ℝ (peak p q) x v) =
      fderiv ℝ (fderiv ℝ (physical p q)) x v := by
  rw [← frozen g, ← diagonal hp.plane g]
  have h : ((0 : Param), v - fderiv ℝ (peak p q) x v) =
      (v, v) - (v, fderiv ℝ (peak p q) x v) := by simp
  rw [h, map_sub, along_graph hp hq g, sub_zero]

theorem mixed (hp : ∀ i, p i 2 = 0) (g : Graph p q x x) (v w : Param) :
    Local.hess (osc p q x) x v w =
      Local.hess (physical p q) x v w + lap (physical p q) x * dot v w := by
  have hd := critical_hess hp (away g) g.1 (critical hp g)
  have e := hd (v + w)
  have h₁ := ((osc_smooth hp (away g) q).isSymmSndFDerivAt (by simp)).eq w v
  have h₂ := ((physical_smooth hp (away g) q).isSymmSndFDerivAt (by simp)).eq w v
  have n : normSq (v + w) = normSq v + normSq w + 2 * dot v w := by
    simp [normSq, dot]
    ring
  simp only [map_add, add_apply, n] at e
  unfold Local.hess at hd ⊢
  rw [hd v, hd w] at e
  linarith only [e, h₁, h₂]

/-- In particular Dpeak is the inverse section Hessian times the physical trace. -/
theorem derivative (hp : Section.Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (g : Graph p q x x) (v w : Param) :
    Local.hess (osc p q x) x (fderiv ℝ (peak p q) x v) w = lap (physical p q) x * dot v w := by
  have h := DFunLike.congr_fun (displacement hp hq g v) w
  have m := mixed hp.plane g v w
  unfold Local.hess at m ⊢
  rw [map_sub, sub_apply, m] at h
  linarith only [h]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Motion
