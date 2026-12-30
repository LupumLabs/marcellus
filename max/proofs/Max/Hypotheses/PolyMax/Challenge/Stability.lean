import Max.Hypotheses.PolyMax.Exterior
import Max.Hypotheses.PolyMax.Regular
import Max.Hypotheses.Electrostatics.ExteriorStability

/-! # Exact count under joint changes of positions and strengths

Nonzero total charge gives a common outer radius. Within that radius
exclude neighborhoods of the old poles and of the complement of the
prescribed open region. On the remaining compact set the regular
branches account for all equilibria.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics ExteriorStability Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {U : Set Space}

private abbrev Data (n : ℕ) := ((Fin n → Space) × (Fin n → ℝ)) × Space

private theorem partial_smooth (q : Fin n → ℝ) {s : Finset (Fin n)}
    (off : ∀ i ∈ s, x ≠ p i) :
    ContDiffAt ℝ 1 (fun z : Data n =>
      ∑ i ∈ s, weight z.1.1 z.1.2 z.2 i • (z.2 - z.1.1 i)) ((p,q),x) := by
  apply ContDiffAt.sum
  intro i hi
  have site : ContDiffAt ℝ 1 (fun z : Data n => z.1.1 i) ((p,q),x) := by fun_prop
  have charge : ContDiffAt ℝ 1 (fun z : Data n => z.1.2 i) ((p,q),x) := by fun_prop
  exact (charge.div ((contDiffAt_snd.dist ℝ site (off i hi)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off i hi)))).smul (contDiffAt_snd.sub site)

/-- Joint smoothness at every observation point off the sites. -/
theorem joint_smooth (q : Fin n → ℝ) (off : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (fun z : ((Fin n → Space) × (Fin n → ℝ)) × Space =>
      field z.1.1 z.1.2 z.2) ((p,q),x) :=
  partial_smooth q (s := Finset.univ) fun i _ => off i

/-- The inverse-square singularity excludes all equilibria near a moving
active site, uniformly for simultaneous changes to all the other data. -/
theorem joint_pole (hp : Function.Injective p) (i : Fin n) (nz : q i ≠ 0) :
    ∀ᶠ z : ((Fin n → Space) × (Fin n → ℝ)) × Space in 𝓝 ((p,q),p i),
      ¬ Equilibrium z.1.1 z.1.2 z.2 := by
  let rest (z : Data n) :=
    ∑ j ∈ Finset.univ.erase i, weight z.1.1 z.1.2 z.2 j • (z.2 - z.1.1 j)
  have hc : ContinuousAt rest ((p,q),p i) :=
    (partial_smooth q (s := Finset.univ.erase i)
      (fun j hj => hp.ne (Finset.mem_erase.mp hj).1.symm)).continuousAt
  have hd : Continuous (fun z : Data n => dist z.2 (z.1.1 i)) := by fun_prop
  have hq : Continuous (fun z : Data n => ‖z.1.2 i‖) := by fun_prop
  have small : ∀ᶠ z in 𝓝 ((p,q),p i), dist z.2 (z.1.1 i) ^ 2 * ‖rest z‖ < ‖z.1.2 i‖ :=
    ((hd.continuousAt.pow 2).mul hc.norm).eventually_lt hq.continuousAt
      (by simpa using norm_pos_iff.mpr nz)
  filter_upwards [small] with z hz root
  have eq : weight z.1.1 z.1.2 z.2 i • (z.2 - z.1.1 i) + rest z = 0 :=
    (Finset.univ.add_sum_erase _ (Finset.mem_univ i)).trans root.2
  apply hz.ne
  rw [eq_neg_of_add_eq_zero_right eq,norm_neg,norm_smul,← dist_eq_norm,weight,
    norm_div,norm_pow,Real.norm_of_nonneg dist_nonneg]
  have ne := dist_ne_zero.mpr (root.1 i)
  field_simp

/-- A common compact neighborhood captures all nearby roots and excludes
every moving pole. The initial roots can be singular. -/
theorem compact_capture (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (op : IsOpen U) (sub : {x | Equilibrium p q x} ⊆ U) :
    ∃ K : Set Space, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ z in 𝓝 (p,q),
      (∀ x ∈ K, ∀ i, x ≠ z.1 i) ∧
      ∀ x, Equilibrium z.1 z.2 x → x ∈ interior K := by
  letI : NeZero n := ⟨fun e => mass (by subst n; simp)⟩
  obtain ⟨R,_,bound⟩ := exterior_exclusion p mass
  let B := Metric.closedBall (0 : Space) R
  let V := U ∩ (range p)ᶜ
  have compact : IsCompact B := isCompact_closedBall _ _
  have openV : IsOpen V := op.inter (finite_range p).isClosed.isOpen_compl
  let A := {z : Data n | ¬ Equilibrium z.1.1 z.1.2 z.2}
  have excl : ({(p,q)} : Set _) ×ˢ (B \ V) ⊆ interior A := by
    rintro ⟨z,x⟩ ⟨rfl : z = (p,q),_,bad⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases pole : x ∈ range p
    · obtain ⟨i,rfl⟩ := pole
      exact joint_pole hp i (hq i)
    have off : ∀ i, x ≠ p i := fun i h => pole ⟨i,h.symm⟩
    have nz : field p q x ≠ 0 := fun h => bad ⟨sub ⟨off,h⟩,pole⟩
    filter_upwards [(joint_smooth q off).continuousAt.eventually_ne nz] with w hw he
    exact hw he.2
  obtain ⟨D,W,hD,hW,base,cover,avoid⟩ :=
    generalized_tube_lemma isCompact_singleton (compact.diff openV) isOpen_interior excl
  obtain ⟨K,hK,inside,out⟩ := exists_compact_between (compact.diff hW) openV
    (fun _ h => by_contra fun hv => h.2 (cover ⟨h.1,hv⟩))
  have near : ∀ᶠ z in 𝓝 (p,q), ∀ i, z.1 i ∉ K := by
    refine eventually_all.mpr fun i => ?_
    have site : Continuous (fun z : (Fin n → Space) × (Fin n → ℝ) => z.1 i) := by fun_prop
    exact site.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds
      (fun h => (out h).2 (mem_range_self i)))
  refine ⟨K,hK,out.trans inter_subset_left,?_⟩
  filter_upwards [hD.mem_nhds (base rfl),bound,near] with z hz outer away
  refine ⟨fun x hx i eq => away i (eq ▸ hx),fun x root => inside ⟨?_,?_⟩⟩
  · change x ∈ Metric.closedBall (0 : Space) R
    simpa using outer x root
  exact fun hw => interior_subset (avoid (a := (z,x)) ⟨hz,hw⟩) root

/-- Exact stability for the whole equilibrium set under joint perturbations.
Every new root stays inside the prescribed open neighborhood. -/
theorem joint_stability (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (op : IsOpen U) (sub : {x | Equilibrium p q x} ⊆ U) :
    ∀ᶠ z in 𝓝 (p,q), {x | Equilibrium z.1 z.2 x}.Finite ∧
      {x | Equilibrium z.1 z.2 x}.ncard = {x | Equilibrium p q x}.ncard ∧
      {x | Equilibrium z.1 z.2 x} ⊆ U ∧
      ∀ x, Equilibrium z.1 z.2 x → Nondegenerate z.1 z.2 x := by
  obtain ⟨K,compact,withinU,near⟩ := compact_capture hp hq mass op sub
  let F (z : (Fin n → Space) × (Fin n → ℝ)) := field z.1 z.2
  have identify : ∀ᶠ z in 𝓝 (p,q), zeros K (F z) = {x | Equilibrium z.1 z.2 x} := by
    filter_upwards [near] with z hz
    ext x
    exact ⟨fun h => ⟨hz.1 x h.1,h.2⟩,fun h => ⟨interior_subset (hz.2 x h),h.2⟩⟩
  obtain ⟨away,inside⟩ := near.self_of_nhds
  have hi : ∀ x ∈ zeros K (F (p,q)), x ∈ interior K := by
    rw [identify.self_of_nhds]
    exact inside
  have hd : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry F) ((p,q),x) :=
    fun x hx => joint_smooth q (away x hx)
  have count := (exact_count compact (fun x hx => (hd x hx).continuousAt) hi
    (fun x h => hd x h.1) (fun x h => (reg x ⟨away x h.1,h.2⟩).2)).2
  rw [identify.self_of_nhds] at count
  filter_upwards [near,identify,count] with z hz eq good
  rw [eq] at good
  exact ⟨good.1,good.2.1,fun x hx => withinU (interior_subset (hz.2 x hx)),
    fun x hx => ⟨hx,(good.2.2 x hx).2⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge
