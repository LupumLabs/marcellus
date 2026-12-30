import Max.Hypotheses.PolyMax.Balance.Lattice.Global.Derivative
import Max.Hypotheses.PolyMax.Balance.Lattice.OffPlane
import Max.Hypotheses.PolyMax.Persistence

/-! # Preserving the off-plane census during symmetric regularization -/

namespace Max.Hypotheses.PolyMax.Balance.Lattice.Family

open Electrostatics Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {m : ℕ} (D : Family m)

theorem small : ∀ᶠ t in 𝓝 (0 : ℝ × ℝ), ∀ i, 0 < D.row t i ∧ D.row t i < D.s ^ 3 := by
  apply eventually_all.mpr
  intro i
  have c : ContinuousAt (fun t => D.row t i) 0 := by
    unfold row
    split_ifs <;> fun_prop
  have h : 0 < D.row 0 i ∧ D.row 0 i < D.s ^ 3 := by
    simpa [row] using uniform_active D.pos
  exact (c.eventually (lt_mem_nhds h.1)).and (c.eventually (gt_mem_nhds h.2))

private theorem keep {J : Type} [Finite J] {x : J → Space} (inj : Function.Injective x)
    (off : ∀ i, x i ∉ affineSpan ℝ (range D.p)) (reg : ∀ i, Nondegenerate D.p (D.q 0) (x i)) :
    ∀ᶠ t in 𝓝 (0 : ℝ × ℝ), ∃ y : J → Space, Function.Injective y ∧ ∀ i,
      y i ∉ affineSpan ℝ (range D.p) ∧ Equilibrium D.p (D.q t) (y i) := by
  choose g base cont good using fun j => regular_branch (reg j)
  have hi := eventually_injective_family cont (by simpa only [base] using inj)
  have outside (j : J) : ∀ᶠ z in 𝓝 (D.p,D.q 0), g j z ∉ affineSpan ℝ (range D.p) := by
    have h : g j (D.p,D.q 0) ∈ (affineSpan ℝ (range D.p) : Set Space)ᶜ := by
      rw [base]; exact off j
    have op := (affineSpan ℝ (range D.p)).closed_of_finiteDimensional.isOpen_compl
    exact (cont j).eventually (op.mem_nhds h)
  have c : Tendsto (fun t => (D.p,D.q t)) (𝓝 (0 : ℝ × ℝ)) (𝓝 (D.p,D.q 0)) :=
    tendsto_const_nhds.prodMk_nhds D.continuous_q.continuousAt
  filter_upwards [c.eventually hi,c.eventually (eventually_all.mpr good),
    c.eventually (eventually_all.mpr outside)] with t h r o
  exact ⟨fun j => g j (D.p,D.q t),h,fun j => ⟨o j,(r j).1⟩⟩

private theorem preserve (c : Choice m D.s D.u) :
    ∀ᶠ t in 𝓝 (0 : ℝ × ℝ), ∃ y : Window m × Bool → Space, Function.Injective y ∧ ∀ i,
      y i ∉ affineSpan ℝ (range D.p) ∧ Equilibrium D.p (D.q t) (y i) := by
  obtain ⟨z,inj,h⟩ := c.points
  apply D.keep ((point_injective D.pos).comp inj)
  · intro i
    exact off m D.pos (h i).1
  · intro i
    obtain ⟨nz,hit,pos⟩ := h i
    rw [D.q_zero]
    exact Lattice.regular D.pos nz hit pos (c.regular _ nz hit)

theorem frequently (c : Choice m D.s D.u) (ctl : Controlled m D.s D.u) :
    ∃ᶠ t in 𝓝 (0 : ℝ × ℝ),
      (∀ i, 0 < D.row t i ∧ D.row t i < D.s^3) ∧
      (∀ x, Equilibrium D.p (D.q t) x → Nondegenerate D.p (D.q t) x) ∧
      (∀ x, Exceptional D.p (D.q t) x → dist x (D.p (.inl 0)) = dist x (D.p (.inl 1))) ∧
      ∃ y : Window m × Bool → Space, Function.Injective y ∧ ∀ i,
        y i ∉ affineSpan ℝ (range D.p) ∧ Equilibrium D.p (D.q t) (y i) := by
  have dense := mem_closure_iff_frequently.mp (Measure.dense_of_ae D.ae_generic 0)
  refine (dense.and_eventually (D.small.and (D.preserve c))).mono ?_
  rintro t ⟨gen,small,keep⟩
  have bound := ctl (D.row t) small
  refine ⟨small,fun x h => Generic.regular gen h (bound x),?_,keep⟩
  intro x hx
  rw [← point_of_zero D.pos (bound x hx).1]
  exact (dist_near _ _ (Or.inl rfl)).trans (dist_near _ _ (Or.inr rfl)).symm

end
end Max.Hypotheses.PolyMax.Balance.Lattice.Family
