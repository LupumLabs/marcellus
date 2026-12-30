import Max.Hypotheses.PolyMax.Offplane.Split.Peak
import Max.Hypotheses.PolyMax.Offplane.Determinant
import Max.Hypotheses.PolyMax.Challenge.Stability
import Max.Hypotheses.PolyMax.Persistence

/-! # Persistence of selected maxima with moving sites and strengths

A nondegenerate planar maximum is a regular ambient equilibrium. Use the physical
implicit branch. Its mass and fold retain their signs by joint continuity. Nonzero
mass forces its position to remain in any fixed plane containing all moving sites.
The argument works for any selected finite family, even when other equilibria are
singular, and without restrictions on total charge or on the signs of the sites.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Stable

open Electrostatics Challenge Filter Topology Peak
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Positions and charges, with all labels retained. -/
abbrev Data (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- Joint continuity of the sum of Coulomb weights off the sites. -/
theorem mass_cont (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContinuousAt (fun z : Data n × Space => ∑ j, weight z.1.1 z.1.2 z.2 j) ((p,q),x) := by
  have d (j : Fin n) : dist x (p j) ≠ 0 := dist_ne_zero.mpr (away j)
  unfold weight
  fun_prop (disch := exact pow_ne_zero _ (d _))

/-- Joint continuity of the planar fold off the sites. -/
theorem fold_cont (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContinuousAt (fun z : Data n × Space => fold z.1.1 z.1.2 z.2) ((p,q),x) := by
  unfold fold
  have d (j : Fin n) : dist x (p j) ≠ 0 := dist_ne_zero.mpr (away j)
  unfold weight
  fun_prop (disch := first | exact pow_ne_zero _ (d _) |
    exact mul_ne_zero (pow_ne_zero _ (d _)) (pow_ne_zero _ (d _)))

/-- The two strict signs of the crest test imply ambient regularity. -/
theorem regular (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (h : Maximum p q v b x) :
    Nondegenerate p q x := by
  have root := mem_iff.mp h.crit
  have signs := (crest_iff hv level h.plane root.1).mp h.down
  let L := fderiv ℝ (field p q) x
  have ne : L.toLinearMap.det ≠ 0 := by
    change (fderiv ℝ (field p q) x).det ≠ 0
    rw [det_field hv level h.plane root.1]
    exact mul_ne_zero signs.1.ne signs.2.ne'
  have inj : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ne))
  exact ⟨root, inj, LinearMap.injective_iff_surjective.mp inj⟩

private theorem in_plane (level : ∀ j, ⟪v, p j⟫ = b) (root : field p q x = 0)
    (hm : ∑ j, weight p q x j ≠ 0) : ⟪v, x⟫ = b := by
  have eq := congrArg (fun z => ⟪v, z⟫) root
  simp only [field, inner_sum, real_inner_smul_right, inner_sub_right, level,
    ← Finset.sum_mul, inner_zero_right] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hm)

/-- Continuous continuation of a single maximum and uniqueness among all nearby
ambient equilibria. The plane restriction is needed only for the maximum claim. -/
theorem branch (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (h : Maximum p q v b x) :
    ∃ g : Data n → Space, g (p,q) = x ∧ ContinuousAt g (p,q) ∧
      (∀ᶠ d in 𝓝 (p,q), (∀ i, ⟪v, d.1 i⟫ = b) → Maximum d.1 d.2 v b (g d)) ∧
      ∀ᶠ z : Data n × Space in 𝓝 ((p,q),x),
        Equilibrium z.1.1 z.1.2 z.2 → g z.1 = z.2 := by
  have reg := regular hv level h
  obtain ⟨g,base,cont,good,uniq⟩ := JetPersistence.persistence_unique_at
    (F := fun d : Data n => field d.1 d.2) (joint_smooth q reg.1.1) reg.1.2 reg.2
  have lim : Tendsto g (𝓝 (p,q)) (𝓝 x) := base ▸ cont.tendsto
  have joint := tendsto_id.prodMk_nhds lim
  have signs := (crest_iff hv level h.plane reg.1.1).mp h.down
  have hm := ((mass_cont q reg.1.1).tendsto.comp joint).eventually (gt_mem_nhds signs.1)
  have hf := ((fold_cont q reg.1.1).tendsto.comp joint).eventually (lt_mem_nhds signs.2)
  have off : ∀ᶠ d in 𝓝 (p,q), ∀ i, g d ≠ d.1 i :=
    eventually_all.mpr fun i => (cont.ne_iff_eventually_ne
      ((continuous_apply i).comp continuous_fst).continuousAt).mp
        (by rw [base]; exact reg.1.1 i)
  refine ⟨g,base,cont,?_,uniq.mono fun _ hu he => hu.mp he.2⟩
  filter_upwards [good, hm, hf, off] with d hd mass fl away plane
  have on := in_plane plane hd.1 (ne_of_lt mass)
  exact maximum hv plane on (mem_iff.mpr ⟨away,hd.1⟩) ((crest_iff hv plane on away).mpr ⟨mass,fl⟩)

/-- Simultaneous persistence of a finite family of distinct maxima in prescribed
open neighborhoods. The neighborhoods need not be disjoint. -/
theorem retain {J : Type*} [Finite J] {X : J → Space} {U : J → Set Space}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (inj : Function.Injective X)
    (h : ∀ a, Maximum p q v b (X a)) (near : ∀ a, U a ∈ 𝓝 (X a)) :
    ∀ᶠ d in 𝓝 (p,q), (∀ i, ⟪v, d.1 i⟫ = b) →
      ∃ Y : J → Space, Function.Injective Y ∧ ∀ a, Y a ∈ U a ∧ Maximum d.1 d.2 v b (Y a) := by
  choose g base cont good _ using fun a => branch hv level (h a)
  have distinct := eventually_injective_family cont (by simpa only [base] using inj)
  have inside : ∀ᶠ d in 𝓝 (p,q), ∀ a, g a d ∈ U a :=
    eventually_all.mpr fun a => (cont a).tendsto (by rw [base]; exact near a)
  filter_upwards [distinct, eventually_all.mpr good, inside] with d hd hg hu plane
  exact ⟨_, hd, fun a => ⟨hu a, hg a plane⟩⟩

end
end Max.Hypotheses.PolyMax.Offplane.Split.Stable
