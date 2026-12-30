import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbLimit

/-! # Simultaneous perturbation of two dominant equilibria

Two positive charges of arbitrarily small strength turn a pair of dominant
critical jets into two genuine nearby nondegenerate plane maxima. The original
sites and strengths stay fixed. For a straddling pair, the two maxima can be
required to remain on opposite open sides of the same marked line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Perturb

open Electrostatics Challenge Jet Actual PerturbSeed PerturbBall PerturbSources PerturbLimit
open Filter Topology Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y e : Space} {b t η : ℝ}
  {U V : Set Space} (A : Seed p q v x) (B : Seed p q v y)

theorem nearby (ne : x ≠ y) (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (hy : ⟪v, y⟫ = b) (hu : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ z ∈ U, Peak (sites A B t) (strengths A B t) v b z := by
  obtain ⟨ε, δ, he, hd, reg⟩ := uniform A B ne
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hu
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), t * ε + dist (centre A t) x < r := by
    have h : ContinuousAt (fun t => t * ε + dist (centre A t) x) 0 := by
      unfold centre
      fun_prop
    exact h.eventually (gt_mem_nhds (by simpa [centre_zero] using hr))
  filter_upwards [self_mem_nhdsWithin, reg, centre_bound A B ne hd he,
    eventually_nhdsWithin_of_eventually_nhds near] with t ht hb h₁ h₂
  obtain ⟨z, hz, top⟩ := exists_peak (sites_level A B level hx hy t)
    (centre_level A hx t) (mul_pos ht he) hd h₁ hb
  refine ⟨z, hs (mem_ball.mpr ?_), top⟩
  exact (dist_triangle _ (centre A t) _).trans_lt
    ((add_lt_add_left (mem_ball.mp hz) _).trans h₂)

theorem injective_near (ne : x ≠ y) (inj : Function.Injective p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (sites A B t) := by
  have old {w : Space} (C : Seed p q v w) : ∀ᶠ t in 𝓝 (0 : ℝ), pole C t ∉ range p := by
    have h : (range p)ᶜ ∈ 𝓝 w := (finite_range p).isClosed.isOpen_compl.mem_nhds
      (fun ⟨i, hi⟩ => (mem_iff.mp C.eq).1 i hi.symm)
    exact (pole_tendsto C).eventually (eventually_mem_set.mpr h)
  have sep := ((pole_tendsto A).sub (pole_tendsto B)).eventually
    (eventually_ne_nhds (sub_ne_zero.mpr ne))
  filter_upwards [old A, old B, sep] with t ha hb hs
  apply Fin.cons_injective_of_injective _ (Fin.cons_injective_of_injective hb inj)
  rintro ⟨j, eq⟩
  cases j using Fin.cases with
  | zero => exact (sub_ne_zero.mp hs) eq.symm
  | succ j => exact ha ⟨j, eq⟩

private theorem small_pole (hu : U ∈ 𝓝 x) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), pole A t ∈ U ∧ 0 < A.c * t ^ 3 ∧ A.c * t ^ 3 < η := by
  have tend : Tendsto (fun t : ℝ => A.c * t ^ 3) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => A.c * t ^ 3) by fun_prop).tendsto 0
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((pole_tendsto A).eventually (eventually_mem_set.mpr hu)),
    eventually_nhdsWithin_of_eventually_nhds (tend.eventually (gt_mem_nhds hη))] with t ht h g
  exact ⟨h, mul_pos A.pos (pow_pos ht _), g⟩

/-- The extension keeps the old configuration, adds two distinct positive sources
in the given neighbourhoods and realizes an actual maximum in each. -/
def Extension (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b η : ℝ) (U V : Set Space)
    (P : Fin (n + 2) → Space) (Q : Fin (n + 2) → ℝ) : Prop :=
  Function.Injective P ∧ (∀ j, ⟪v, P j⟫ = b) ∧
  (∀ j : Fin n, P j.succ.succ = p j ∧ Q j.succ.succ = q j) ∧
  P 0 ∈ U ∧ P 1 ∈ V ∧ Q 0 ∈ Ioo 0 η ∧ Q 1 ∈ Ioo 0 η ∧
  (∃ z ∈ U, Peak P Q v b z) ∧ ∃ z ∈ V, Peak P Q v b z

/-- The two constructions work simultaneously for every sufficiently small
positive scale. The second maximum is transferred by the exact swap identity. -/
theorem eventually_extension (ne : x ≠ y) (inj : Function.Injective p)
    (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Extension p q v b η U V (sites A B t) (strengths A B t) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (injective_near A B ne inj),
    small_pole A hu hη, small_pole B hv hη, nearby A B ne level hx hy hu,
    nearby B A ne.symm level hy hx hv] with t hi pa pb x₀ y₀
  obtain ⟨z, mem, top⟩ := y₀
  exact ⟨hi, sites_level A B level hx hy t, fun _ => ⟨rfl, rfl⟩, pa.1, pb.1, pa.2, pb.2,
    x₀, z, mem, swap A B t top⟩

/-- Arbitrarily small positive poles suffice at two distinct dominant critical jets,
including the case where one or both original plane Hessians are singular. -/
theorem two_poles (C : Axes v) (ne : x ≠ y) (inj : Function.Injective p)
    (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (ax : ∀ j, x ≠ p j) (ay : ∀ j, y ≠ p j)
    (dx : Dominant (load (coord C ∘ p) (coord C x) q))
    (dy : Dominant (load (coord C ∘ p) (coord C y) q))
    (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) (hη : 0 < η) :
    ∃ P Q, Extension p q v b η U V P Q := by
  obtain ⟨X⟩ := exists_seed C level hx ax dx
  obtain ⟨Y⟩ := exists_seed C level hy ay dy
  obtain ⟨t, h⟩ := (eventually_extension X Y ne inj level hx hy hu hv hη).exists
  exact ⟨_, _, h⟩

/-- A dominant straddling pair with two negative sites would give a genuine
counterexample to S1 with the same marks, all old charges and just two new positives. -/
theorem straddling {k l : Fin n} (C : Axes v) (inj : Function.Injective p)
    (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (kl : k ≠ l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (perp : ⟪e, p l - p k⟫ = 0) (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0)
    (ax : ∀ j, x ≠ p j) (ay : ∀ j, y ≠ p j)
    (dx : Dominant (load (coord C ∘ p) (coord C x) q))
    (dy : Dominant (load (coord C ∘ p) (coord C y) q)) (hη : 0 < η) :
    ∃ (P : Fin (n + 2) → Space) (Q : Fin (n + 2) → ℝ),
      Extension p q v b η {z | 0 < ⟪e, z - p k⟫} {z | ⟪e, z - p k⟫ < 0} P Q ∧
        let i := k.succ.succ
        let j := l.succ.succ
        i ≠ j ∧ Q i < 0 ∧ Q j < 0 ∧ (∀ a, a ≠ i → a ≠ j → 0 < Q a) ∧
        ⟪e, P j - P i⟫ = 0 ∧
        ∃ X Y, Peak P Q v b X ∧ Peak P Q v b Y ∧ 0 < ⟪e, X - P i⟫ ∧ ⟪e, Y - P i⟫ < 0 := by
  have ne : x ≠ y := fun eq => up.not_ge (eq.symm ▸ dn.le)
  have cont : Continuous (fun z => ⟪e, z - p k⟫) := by fun_prop
  obtain ⟨P, Q, ext⟩ := two_poles C ne inj level hx hy ax ay dx dy
    ((isOpen_lt continuous_const cont).mem_nhds up)
    ((isOpen_lt cont continuous_const).mem_nhds dn) hη
  refine ⟨P, Q, ext, ?_⟩
  obtain ⟨_, _, old, _, _, qa, qb, ⟨X, Xp, Xm⟩, ⟨Y, Yn, Ym⟩⟩ := ext
  dsimp only
  simp only [(old k).1, (old l).1, (old k).2, (old l).2]
  refine ⟨fun h => kl (Fin.succ_injective _ (Fin.succ_injective _ h)), hk, hl,
    ?_, perp, X, Y, Xm, Ym, Xp, Yn⟩
  intro a
  cases a using Fin.cases with
  | zero => exact fun _ _ => qa.1
  | succ a =>
    cases a using Fin.cases with
    | zero => exact fun _ _ => qb.1
    | succ a =>
      rw [(old a).2]
      exact fun h g => pos a (fun e => h (by rw [e])) (fun e => g (by rw [e]))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Perturb
