import Max.Hypotheses.Electrostatics.LineProfiles
import Max.Hypotheses.Electrostatics.MirrorSupport

/-! # The six-site example escapes every line and circle through the origin

The general line bound excludes infinite intersections. Inversion in
the support sphere sends circles through the origin to lines.
-/

namespace Max.Hypotheses.Electrostatics.MirrorShape

open MirrorArc MirrorArc.Example EuclideanGeometry Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

/-- Every exceptional equilibrium for the integer example lies in the mirror plane. -/
theorem planar {p : Point} (he : Exceptional (sites x y z) signs p) : p 2 = 0 := by
  obtain ⟨_, total, moment⟩ := (exceptional_iff ..).mp he
  let w := weight (sites x y z) signs p
  change ∑ i, w i = 0 at total
  change ∑ i, w i • sites x y z i = 0 at moment
  have h (i : Fin 3) := congrArg (fun v : Point => v i) moment
  have h0 := h 0
  have h1 := h 1
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_three, sites, x, y, z] at total h0 h1
  have e0 : w (.inl 0) = -w (.inr 0) := by linarith
  have eq : dist p (sites x y z (.inl 0)) ^ 3 = dist p (sites x y z (.inr 0)) ^ 3 := by
    simpa [w, weight, signs, neg_div] using e0
  have eq' := (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 3 ≠ 0)).mp eq
  have sq := congrArg (fun t : ℝ => t ^ 2) eq'
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at sq
  norm_num [sites, x, y, z, Real.dist_eq, sq_abs] at sq
  linarith

private def line (a b c d t : ℝ) : Point := !₂[a + b * t, c + d * t, 0]

private theorem finite_parameters (a b c d : ℝ) (dir : b ^ 2 + d ^ 2 ≠ 0) :
    Set.Finite {t | Exceptional (sites x y z) signs (line a b c d t)} := by
  let v : Point := !₂[b, d, 0]
  have nv : v ≠ 0 := by
    intro h
    have e : b = 0 := congrArg (fun z : Point => z 0) h
    have f : d = 0 := congrArg (fun z : Point => z 1) h
    simp [e, f] at dir
  let o : Point := !₂[a, c, 0]
  have eq (t) : line a b c d t = o + t • v := by
    ext i
    fin_cases i <;> simp [line, o, v, mul_comm]
  have inj : Function.Injective (line a b c d) := by
    intro t u e
    rw [eq, eq] at e
    exact smul_left_injective ℝ nv (add_left_cancel e)
  obtain ⟨hp, span, unit⟩ := support x y z (by intro i; fin_cases i <;> norm_num [z])
    (by norm_num [x, y])
  have hq (i) : signs i ≠ 0 := fun h => by simpa [h] using unit i
  by_contra inf
  have cost := (IsLine.range o nv).eight_le hp hq span
    ((Set.Infinite.image inj.injOn inf).mono (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, (eq t).symm⟩, ht⟩))
  simp at cost

theorem finite_line (A B D : ℝ) (nonzero : B ≠ 0 ∨ D ≠ 0) :
    Set.Finite {p | Exceptional (sites x y z) signs p ∧ A + B * p 0 + D * p 1 = 0} := by
  rcases nonzero with hB | hD
  · let l := line (-A / B) (-D / B) 0 1
    apply ((finite_parameters (-A / B) (-D / B) 0 1 (by positivity)).image l).subset
    rintro p ⟨he, eq⟩
    have hp : l (p 1) = p := by
      ext i
      fin_cases i <;> simp [l, line, planar he]
      field_simp
      linear_combination -eq
    exact ⟨p 1, show Exceptional _ _ (l (p 1)) by rw [hp]; exact he, hp⟩
  · let l := line 0 1 (-A / D) (-B / D)
    apply ((finite_parameters 0 1 (-A / D) (-B / D) (by positivity)).image l).subset
    rintro p ⟨he, eq⟩
    have hp : l (p 0) = p := by
      ext i
      fin_cases i <;> simp [l, line, planar he]
      field_simp
      linear_combination -eq
    exact ⟨p 0, show Exceptional _ _ (l (p 0)) by rw [hp]; exact he, hp⟩

private theorem inverse {p : Point} (he : Exceptional (sites x y z) signs p) :
    Exceptional (sites x y z) signs (inversion 0 3 p) := by
  have rad (i) : dist (0 : Point) (sites x y z i) = 3 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mp
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    rcases i with i | i <;> fin_cases i <;> norm_num [sites, x, y, z, Real.dist_eq]
  have center : Center (sites x y z) 0 := fun i j => (rad i).trans (rad j).symm
  have distinct := (support x y z (by intro i; fin_cases i <;> norm_num [z])
    (by norm_num [x, y])).1
  haveI : Nontrivial (Fin 3 ⊕ Fin 3) := ⟨⟨.inl 0, .inr 0, by simp⟩⟩
  simpa only [rad] using he.inverse distinct center (.inl 0)

/-- Every line or circle through the origin meets the exceptional
set of the six charges in only finitely many points. -/
theorem finite_intersection (A B D : ℝ) (nonzero : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) :
    Set.Finite {p | Exceptional (sites x y z) signs p ∧
      A * (p 0 ^ 2 + p 1 ^ 2) + B * p 0 + D * p 1 = 0} := by
  have norm {p : Point} (he : Exceptional (sites x y z) signs p) :
      dist p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [dist_zero_right, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, planar he]
    simp
  by_cases h : B ≠ 0 ∨ D ≠ 0
  · let inv := inversion (0 : Point) 3
    apply (((finite_line (9 * A) B D h).image inv).insert 0).subset
    rintro p ⟨he, eq⟩
    by_cases hp : p = 0
    · exact Set.mem_insert_iff.mpr (.inl hp)
    apply Set.mem_insert_of_mem
    refine ⟨inv p, ⟨inverse he, ?_⟩, inversion_inversion 0 (by norm_num) p⟩
    rw [← norm he] at eq
    have nz := dist_ne_zero.mpr hp
    simp only [inv, inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination 9 * eq
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    have hA : A ≠ 0 := by simpa using nonzero
    apply (Set.finite_singleton (0 : Point)).subset
    rintro p ⟨he, eq⟩
    rw [← norm he] at eq
    simpa [hA] using eq

/-- A regular exceptional arc through the origin satisfies no nontrivial
generalized circle equation on any neighborhood of its base parameter. -/
theorem no_circle {γ : ℝ → Point} {t : ℝ} (origin : γ t = 0) (regular : deriv γ t ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, Exceptional (sites x y z) signs (γ s))
    (A B D E : ℝ)
    (eq : ∀ᶠ s in 𝓝 t, A * (γ s 0 ^ 2 + γ s 1 ^ 2) + B * γ s 0 + D * γ s 1 + E = 0) :
    A = 0 ∧ B = 0 ∧ D = 0 ∧ E = 0 := by
  have hE : E = 0 := by simpa [origin] using eq.self_of_nhds
  subst E
  by_cases nz : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0
  · let S := {p | Exceptional (sites x y z) signs p ∧
        A * (p 0 ^ 2 + p 1 ^ 2) + B * p 0 + D * p 1 = 0}
    have closed : IsClosed (S \ {0}) := (finite_intersection A B D nz).sdiff.isClosed
    have ev : ∀ᶠ s in 𝓝 t, γ s ∈ (S \ {0})ᶜ :=
      (differentiableAt_of_deriv_ne_zero regular).continuousAt.eventually
        (closed.isOpen_compl.mem_nhds (by simp [origin]))
    have zero : γ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [he, eq, ev] with s hs hq hv
      have hm : γ s ∈ S := ⟨hs, by simpa using hq⟩
      exact by_contra fun h => hv ⟨hm, h⟩
    exact (regular (by rw [zero.deriv_eq, deriv_const])).elim
  · push Not at nz
    exact ⟨nz.1, nz.2.1, nz.2.2, rfl⟩

/-- The integer witness has a regular analytic exceptional arc
through the origin. No neighborhood of that point on the arc lies on a line or circle. -/
theorem noncircular_arc :
    ∃ γ : ℝ → Point, γ 1 = 0 ∧
      (∀ᶠ t in 𝓝 1, AnalyticAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
        Exceptional (sites x y z) signs (γ t) ∧ γ t 2 = 0 ∧ ratio x y z (γ t) = t) ∧
      ∀ A B D E : ℝ,
        (∀ᶠ t in 𝓝 1, A * (γ t 0 ^ 2 + γ t 1 ^ 2) + B * γ t 0 + D * γ t 1 + E = 0) →
          A = 0 ∧ B = 0 ∧ D = 0 ∧ E = 0 := by
  obtain ⟨γ, origin, hγ⟩ := arc x y z (by intro i; fin_cases i <;> norm_num [z])
    (by norm_num [z]) (by intro i; fin_cases i <;> norm_num [x, y, z]) (by norm_num [x, y])
  refine ⟨γ, origin, ?_, no_circle origin hγ.self_of_nhds.2.1 (hγ.mono fun _ h => h.2.2.1)⟩
  filter_upwards [hγ] with t ht
  exact ⟨ht.1, ht.2.1, ht.2.2.1, planar ht.2.2.1, ht.2.2.2⟩

end
end Max.Hypotheses.Electrostatics.MirrorShape
