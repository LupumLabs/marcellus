import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaGradient

/-! # Persistence of an isolated zero of a nonnegative objective

Each sufficiently small linear tilt has a critical point arbitrarily
near the original strict minimum. This only requires strict growth on
one compact boundary. No order of vanishing is prescribed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaTilt

open HeightApolloniusFormula HeightApolloniusFormulaDiff HeightApolloniusFormulaGradient
open Filter Topology Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {b d : ℕ} {r : Fin b → Space} {f : Space → ℝ} {x c : Space} {U : Set Space}

def Strict (f : Space → ℝ) (x : Space) :=
  f x = 0 ∧ ∀ᶠ y in 𝓝 x, y ≠ x → 0 < f y

def tilt (f : Space → ℝ) (c y : Space) := f y - ⟪c,y⟫

theorem first (h : DifferentiableAt ℝ f x) (loc : IsLocalMin (tilt f c) x) :
    grad f x = c := by
  have step := h.hasFDerivAt.fun_sub (innerSL ℝ c).hasFDerivAt
  have eq := sub_eq_zero.mp (loc.hasFDerivAt_eq_zero step)
  ext i
  change fderiv ℝ f x (unit i) = c i
  rw [eq,unit,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,one_mul]

theorem boundary (h : Built r d f) (eq : f x = 0) {δ : ℝ}
    (edge : ∀ y ∈ sphere x δ, Off r y ∧ 0 < f y) :
    ∀ᶠ c in 𝓝 (0 : Space), ∀ y ∈ sphere x δ, tilt f c x < tilt f c y := by
  apply (isCompact_sphere x δ).eventually_forall_of_forall_eventually
  intro y hy
  obtain ⟨away,pos⟩ := edge y hy
  have left : ContinuousAt (fun z : Space × Space => tilt f z.1 x) (0,y) :=
    continuousAt_const.sub (continuousAt_fst.inner continuousAt_const)
  have right : ContinuousAt (fun z : Space × Space => tilt f z.1 z.2) (0,y) :=
    ((diff h away).continuousAt.comp continuousAt_snd).sub
      (continuousAt_fst.inner continuousAt_snd)
  exact left.eventually_lt right (by simpa [tilt,eq] using pos)

theorem approach (h : Built r d f) (off : Off r x) (good : Strict f x) (nearU : U ∈ 𝓝 x) :
    ∀ᶠ c in 𝓝 (0 : Space), ∃ y ∈ U, Off r y ∧ grad f y = c := by
  obtain ⟨δ,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem nearU ((near off).and good.2))
  have side (y) (hy : y ∈ sphere x δ) : Off r y ∧ 0 < f y := by
    obtain ⟨_,away,rise⟩ := sub (sphere_subset_closedBall hy)
    exact ⟨away,rise (dist_pos.mp ((mem_sphere.mp hy).symm ▸ pos))⟩
  filter_upwards [boundary h good.1 side] with c larger
  have ct : ContinuousOn (tilt f c) (closedBall x δ) := by
    intro y hy
    exact ((diff h (sub hy).2.1).continuousAt.sub
      (continuousAt_const.inner continuousAt_id)).continuousWithinAt
  have center := mem_closedBall_self pos.le (x := x)
  obtain ⟨y,hy,win⟩ := (isCompact_closedBall x δ).exists_isMinOn ⟨_,center⟩ ct
  have inside : y ∈ ball x δ :=
    mem_ball.mpr ((mem_closedBall.mp hy).lt_of_ne fun eq =>
      (larger y (mem_sphere.mpr eq)).not_ge (win center))
  exact ⟨y,(sub hy).1,(sub hy).2.1,first (diff h (sub hy).2.1)
    (win.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds inside) ball_subset_closedBall))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaTilt
