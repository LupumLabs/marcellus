import Max.Hypotheses.PolyMax.Balance.Lattice.Windows
import Max.Hypotheses.PolyMax.Parametric

/-! # Regular values in the symmetric family

The same two amplitudes work in every window. A single application of
the equal-dimensional critical image theorem covers both sides of the
site plane. It makes no assertion about equilibria outside the bisector.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

def flip (z : ℝ × ℝ) : ℝ × ℝ := (z.1,-z.2)

@[simp] theorem target_flip (m : ℕ) (s : ℝ) (z : ℝ × ℝ) :
    target m s (flip z) = target m s z := by
  simp [target,first,mass,moment,wt,radius,near,far,flip]

@[simp] theorem slope_flip (s : ℝ) (u z : ℝ × ℝ) :
    slope s u (flip z) = slope s u z := by
  simp [slope,near,far,flip]

variable {m : ℕ}

structure Choice (m : ℕ) (s : ℝ) (u : ℝ × ℝ) : Prop where
  fst_pos : 0 < u.1
  snd_pos : 0 < amplitude s u
  roots : ∀ i : Window m, ∃ z ∈ inside i, target m s z = u ∧ 0 < slope s u z
  regular : ∀ z : ℝ × ℝ, z.2 ≠ 0 → target m s z = u →
    Function.Injective (fderiv ℝ (target m s) z)

theorem select (m : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ u : ℝ × ℝ, Choice m s u := by
  let good (s : ℝ) (u : ℝ × ℝ) := 0 < u.1 ∧ 0 < amplitude s u ∧
    ∀ i : Window m, ∃ z ∈ inside i, target m s z = u ∧ 0 < slope s u z
  have joint : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), good p.1 p.2 := by
    have pos : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), 0 < amplitude p.1 p.2 :=
      (show ContinuousAt (fun p : ℝ × ℝ × ℝ => amplitude p.1 p.2) (0,1,0) by
        unfold amplitude; fun_prop).eventually (lt_mem_nhds (by norm_num [amplitude]))
    have fst : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), 0 < p.2.1 :=
      continuousAt_snd.fst.eventually (lt_mem_nhds zero_lt_one)
    exact fst.and (pos.and (eventually_all.mpr reach))
  rw [nhds_prod_eq] at joint
  filter_upwards [joint.curry] with s h
  have pos := Measure.measure_pos_of_mem_nhds (μ := Measure.addHaar) (show {u | good s u} ∈ 𝓝 (1,0) from h)
  by_contra bad
  apply pos.ne'
  apply measure_mono_null _ (Parametric.critical_image Measure.addHaar (target m s))
  intro u hu
  change good s u at hu
  by_contra outside
  refine bad ⟨u,hu.1,hu.2.1,hu.2.2,fun z hz eq => ?_⟩
  by_contra singular
  exact outside ⟨z,⟨diff_target m s hz,singular⟩,eq⟩

/-- A separate preimage in each window on each side of the site plane. -/
theorem Choice.points {s : ℝ} {u : ℝ × ℝ} (c : Choice m s u) :
    ∃ z : Window m × Bool → ℝ × ℝ, Function.Injective z ∧ ∀ i,
      (z i).2 ≠ 0 ∧ target m s (z i) = u ∧ 0 < slope s u (z i) := by
  choose v hv eq pos using c.roots
  let z (i : Window m × Bool) := if i.2 then v i.1 else flip (v i.1)
  have fst (i) : (z i).1 = (v i.1).1 := by simp [z,flip]; split <;> rfl
  refine ⟨z,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,d⟩ e
    have h : i = j := same_window (hv i) (hv j) (by rw [← fst (i,b),← fst (j,d),e])
    subst j
    have y := congrArg Prod.snd e
    cases b <;> cases d <;> simp [z,flip] at y ⊢ <;> linarith [height (hv i)]
  · rintro ⟨i,b⟩
    have nz := (height (hv i)).ne'
    cases b <;> simp [z,eq,pos,nz,show (flip (v i)).2 ≠ 0 from neg_ne_zero.mpr nz]

end
end Max.Hypotheses.PolyMax.Balance.Lattice
