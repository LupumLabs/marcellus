import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableLocal

/-! # Upper control under perturbations

At a limit of maxima the planar Hessian can become semidefinite and the sum of
weights can vanish. Keep these weak inequalities explicitly. Under the usual
exclusions of coincident poles, zero strengths and zero total charge, every
nearby maximum must lie near one of these weak points. In particular, one
actual maximum with no other weak point persists as the unique maximum.
This does not ask for regularity at any other equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableUpper

open Electrostatics Challenge Filter Topology Ridge RidgeStableLocal
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- Closed sign tests away from the poles. These conditions alone do not assert
that the potential has a local maximum. -/
structure Weak (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (x : Space) :
    Prop where
  eq : x ∈ equilibria q p
  plane : ⟪v, x⟫ = b
  mass : ∑ j, weight p q x j ≤ 0
  down : ∀ u : Space, ⟪v, u⟫ = 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] ≤ 0

theorem weak (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (h : Maximum p q v b x) :
    Weak p q v b x := by
  have off := (mem_iff.mp h.1).1
  have hm := ((Offplane.crest_iff hv level h.2.1 off).mp h.2.2).1
  refine ⟨h.1,h.2.1,hm.le,?_⟩
  intro u hu
  by_cases ne : u = 0
  · simp [ne, Offplane.hessian_self off]
  exact (h.2.2 u hu ne).le

private theorem exclude (off : ∀ j, x ≠ p j) (h : ¬Weak p q v b x) :
    ∀ᶠ z : Data n × Space in 𝓝 ((p,q),x), ¬Weak z.1.1 z.1.2 v b z.2 := by
  by_cases eq : field p q x = 0
  · by_cases on : ⟪v, x⟫ = b
    · by_cases hm : ∑ j, weight p q x j ≤ 0
      · have bad : ¬∀ u : Space, ⟪v, u⟫ = 0 →
            iteratedFDeriv ℝ 2 (potential q p) x ![u, u] ≤ 0 :=
          fun good => h ⟨mem_iff.mpr ⟨off,eq⟩,on,hm,good⟩
        push Not at bad
        obtain ⟨u,hu,pos⟩ := bad
        rw [Offplane.hessian_self off] at pos
        have d (j : Fin n) : dist x (p j) ≠ 0 := dist_ne_zero.mpr (off j)
        have hc : ContinuousAt (fun z : Data n × Space =>
            3 * (∑ j, z.1.2 j / dist z.2 (z.1.1 j) ^ 5 * ⟪z.2 - z.1.1 j, u⟫ ^ 2) -
              (∑ j, weight z.1.1 z.1.2 z.2 j) * ‖u‖ ^ 2) ((p,q),x) := by
          unfold weight
          fun_prop (disch := exact pow_ne_zero _ (d _))
        filter_upwards [hc.eventually (lt_mem_nhds pos)] with z hz weak
        have test := weak.down u hu
        rw [Offplane.hessian_self (mem_iff.mp weak.eq).1] at test
        exact hz.not_ge test
      filter_upwards [(mass_cont q off).eventually (lt_mem_nhds (lt_of_not_ge hm))]
        with z hz weak using hz.not_ge weak.mass
    have hc : Continuous (fun z : Data n × Space => ⟪v, z.2⟫) := by fun_prop
    filter_upwards [(hc.tendsto ((p,q),x)).eventually_ne on] with z hz weak using hz weak.plane
  filter_upwards [(joint_smooth q off).continuousAt.eventually_ne eq] with z hz weak
  exact hz (mem_iff.mp weak.eq).2

/-- Any conclusion locally valid at every weak point holds at all weak points
for sufficiently small joint changes to positions and strengths. -/
theorem capture (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (total : ∑ j, q j ≠ 0) {Q : Data n → Space → Prop}
    (localize : ∀ x, Weak p q v b x → ∀ᶠ z : Data n × Space in 𝓝 ((p,q),x),
      Weak z.1.1 z.1.2 v b z.2 → Q z.1 z.2) :
    ∀ᶠ d in 𝓝 (p,q), ∀ y, Weak d.1 d.2 v b y → Q d y := by
  obtain ⟨K,compact,_,inside⟩ := compact_capture hp hq total isOpen_univ (Set.subset_univ _)
  have near : ∀ᶠ d in 𝓝 (p,q), ∀ y ∈ K, Weak d.1 d.2 v b y → Q d y := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    by_cases h : Weak p q v b x
    · exact localize x h
    exact (exclude (inside.self_of_nhds.1 x hx) h).mono fun _ bad weak => (bad weak).elim
  filter_upwards [inside,near] with d hd good y weak
  exact good y (interior_subset (hd.2 y (mem_iff.mp weak.eq))) weak

/-- An isolated strict maximum which exhausts all weak points remains the
unique maximum on every sufficiently close configuration in the plane. -/
theorem exactly_one (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (total : ∑ j, q j ≠ 0) (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (strict : Maximum p q v b x) (all : ∀ y, Weak p q v b y → y = x) :
    ∀ᶠ d in 𝓝 (p,q), (∀ j, ⟪v, d.1 j⟫ = b) → ∃! y, Maximum d.1 d.2 v b y := by
  obtain ⟨g,_,_,good,uniq⟩ := branch hv level strict
  have localize : ∀ y, Weak p q v b y →
      ∀ᶠ z : Data n × Space in 𝓝 ((p,q),y), Weak z.1.1 z.1.2 v b z.2 → g z.1 = z.2 := by
    intro y hy
    rw [all y hy]
    exact uniq.mono fun _ u w => u (mem_iff.mp w.eq)
  have hi := capture hp hq total (Q := fun d y => g d = y) localize
  filter_upwards [good,hi] with d ex le plane
  exact ⟨g d, ex plane, fun y hy => (le y (weak hv plane hy)).symm⟩

/-- Absence of all weak points persists, even when some other equilibrium
is singular. -/
theorem none (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (total : ∑ j, q j ≠ 0) (hv : ‖v‖ = 1) (all : ∀ y, ¬Weak p q v b y) :
    ∀ᶠ d in 𝓝 (p,q), (∀ j, ⟪v, d.1 j⟫ = b) → ∀ y, ¬Maximum d.1 d.2 v b y := by
  have hi := capture (v := v) (b := b) hp hq total (Q := fun _ _ => False)
    (fun y hy => (all y hy).elim)
  exact hi.mono fun _ h plane y hy => h y (weak hv plane hy)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableUpper
