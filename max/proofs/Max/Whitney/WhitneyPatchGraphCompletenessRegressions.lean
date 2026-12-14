import Max.Whitney.WhitneyPatchGraphRegressions
import Max.Whitney.WhitneyPatchGraphCompleteness

/-! Exact regressions for seam-graph completeness, over `ℚ`.

On the three-wedge Whitney ball the face seams glue every edge, so `balanced_exclusion_iff` applies
(`face_exclusion_iff`). A budget is excluded exactly when it is below `3/4` (`excluded_iff`), and
the existing certificate witnesses every nonnegative such budget (`certificate_instance`). The
minimizer has some certificate of its own with pairing `3/4` (`exists_tight_of_isMin`), and the
existing adjoint field is `4/3` times the minimizer's restriction. Nothing is claimed about the two
sets of seam reactions, which balance does not determine in general (`axisCycle_balanced`). The
unfilled two-arc tree on the same patches is not glued, and there every budget in `[0, 3/4)` is
truly excluded while no balanced arc certificate passes the strict test at that budget: the broken
gradient is matched on the arcs with unit work and zero energy.

`ReactionHeight` proves a joint lower bound on two glued patches sharing one edge. The minimizer
has height one and its copy balances with work covector and reaction `x ↦ 7 x`. Every certificate
`(q, y, μ)` passing the strict test at budget `0` has `y 1 = μ 1 = 7 q.1`, so
`7 ≤ max (height q.1) (height (μ 1))`. The theorem bounds neither height alone.
-/

namespace Max.WhitneyPatchGraphCompletenessRegressions

open LinearMap (BilinForm)
open PatchCurlChartSoundness (Chart)
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainWork)
open WhitneyPatchGraphTopology (Glued)
open WhitneyPatchGraphSoundness (Matched Balanced Reactions reducedEnergy rowCovector jump trace)

set_option autoImplicit false

namespace Ball

open WhitneyPatchGraphRegressions.Ball

/-- A budget is excluded exactly when it is below the conforming minimum `3/4`. -/
theorem excluded_iff {budget : ℚ} :
    (¬ ∃ g : Fin 10 → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active curl (restrict active g) (restrict active g) ≤ budget) ↔ budget < 3 / 4 := by
  constructor
  · intro none
    by_contra high
    exact none ⟨conforming, conforming_work, by rw [conforming_energy]; exact not_lt.mp high⟩
  · exact fun low => excludes low

/-- `balanced_exclusion_iff` on the face seams in the identity charts. -/
theorem face_exclusion_iff {budget : ℚ} (nonneg : 0 ≤ budget) :
    (¬ ∃ g : Fin 10 → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active curl (restrict active g) (restrict active g) ≤ budget) ↔
    ∃ (z : Fields active ℚ) (y : ℚ →ₗ[ℚ] ℚ) (ρ : Reactions (F := ℚ) active faceLeft faceRight),
      Balanced active faceLeft faceRight (chart faceLeft faceRight) ρ z y ∧
      budget * reducedEnergy active faceLeft faceRight (chart faceLeft faceRight) z < (y 1) ^ 2 :=
  WhitneyPatchGraphCompleteness.balanced_exclusion_iff active faceLeft faceRight curl work
    (chart faceLeft faceRight) face_glued curl_posSemidef nonneg

/-- The existing certificate witnesses `face_exclusion_iff` at every nonnegative budget below
`3/4`. -/
theorem certificate_instance {budget : ℚ} (nonneg : 0 ≤ budget) (low : budget < 3 / 4) :
    (¬ ∃ g : Fin 10 → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active curl (restrict active g) (restrict active g) ≤ budget) :=
  (face_exclusion_iff nonneg).mpr ⟨restrict active dual, LinearMap.id, faceReactions, balanced,
    by rw [dual_energy]; norm_num; linarith⟩

/-- The minimizer is a completeness witness. Some work covector and seam reactions balance the
restriction of `conforming` with pairing `3/4`, and the existing adjoint field is `4/3` times
that restriction. The reactions are existential and are not compared with the existing ones. -/
theorem minimizer_certificate :
    (∃ (y : ℚ →ₗ[ℚ] ℚ) (ρ : Reactions (F := ℚ) active faceLeft faceRight),
      (∀ x, chainForm active curl (restrict active conforming) x = y (chainWork active work x) +
        rowCovector active faceLeft faceRight ρ (jump active faceLeft faceRight x)) ∧
      y 1 = 3 / 4) ∧
    restrict active dual = (4 / 3 : ℚ) • restrict active conforming := by
  refine ⟨?_, (congrArg (restrict (F := ℚ) active)
    (by decide +kernel : dual = (4 / 3 : ℚ) • conforming)).trans (map_smul _ _ _)⟩
  obtain ⟨y, ρ, balance, pairing⟩ :=
    WhitneyPatchGraphCompleteness.exists_tight_of_isMin active faceLeft faceRight curl work
      face_glued curl_posSemidef (g := conforming) fun f hf => by
        rw [conforming_work] at hf
        rw [conforming_energy]
        exact minimum.2 ⟨f, hf, rfl⟩
  rw [conforming_work, conforming_energy] at pairing
  exact ⟨y, ρ, balance, pairing⟩

/-- Completeness fails on the unfilled two-arc tree `0 - 1 - 2`, which is not glued. Every budget
in `[0, 3/4)` is truly excluded, yet no `Balanced` certificate on the two arcs, through any
charts, passes the strict test, by `balanced_excludes_matched` on the broken gradient. -/
theorem tree_incomplete {S : Fin 3 → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℚ (S i)]
    {P : (i : Fin 3) → Local active ℚ i →ₗ[ℚ] S i}
    (c : ∀ i, Chart (curl i) (trace (F := ℚ) active Fin.castSucc Fin.succ i) (work i) (P i))
    {budget : ℚ} (nonneg : 0 ≤ budget) (low : budget < 3 / 4) :
    ¬ Glued (Fin.castSucc : Fin 2 → Fin 3) Fin.succ active ∧
    (¬ ∃ g : Fin 10 → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active curl (restrict active g) (restrict active g) ≤ budget) ∧
    ¬ ∃ (z : (i : Fin 3) → S i) (y : ℚ →ₗ[ℚ] ℚ)
      (ρ : Reactions (F := ℚ) active (Fin.castSucc : Fin 2 → Fin 3) Fin.succ),
      Balanced active Fin.castSucc Fin.succ c ρ z y ∧
      budget * reducedEnergy active Fin.castSucc Fin.succ c z < (y 1) ^ 2 := by
  refine ⟨tree_not_glued, excluded_iff.mpr low, ?_⟩
  rintro ⟨z, y, ρ, arcs, strict⟩
  exact WhitneyPatchGraphCompleteness.balanced_excludes_matched active Fin.castSucc Fin.succ curl
    work arcs curl_posSemidef 1 budget strict
    ⟨broken, broken_tree_matched, broken_work, by rw [broken_energy]; exact nonneg⟩

/-- The existing reactions plus `1, -1, 1` on the axis edge `ab` of the seams `01, 02, 12`. -/
def axisCycle : Reactions (F := ℚ) active faceLeft faceRight :=
  fun s => faceReactions s +
    (![1, -1, 1] : Fin 3 → ℚ) s • LinearMap.proj ⟨faceEdge s 0, faceEdge_mem s 0⟩

/-- Balance does not determine the seam reactions: the existing adjoint and covector balance
against both `faceReactions` and the different `axisCycle`. -/
theorem axisCycle_balanced :
    Balanced active faceLeft faceRight (chart faceLeft faceRight) axisCycle (restrict active dual)
      LinearMap.id ∧ axisCycle ≠ faceReactions := by
  refine ⟨Balanced.ofBasis active faceLeft faceRight (fun i => Pi.basisFun ℚ (active i))
    (fun i => (curl_posSemidef i).isSymm) ?_, fun same => ?_⟩
  · simp only [Pi.basisFun_apply]
    decide +kernel
  · have := congrArg (fun ρ : Reactions (F := ℚ) active faceLeft faceRight => ρ 0 fun _ => 1) same
    revert this
    decide +kernel

end Ball

namespace ReactionHeight

/-- The height of a rational in lowest terms: the larger of `|num|` and `den`. -/
def height (t : ℚ) : ℕ := max t.num.natAbs t.den

/-- A nonzero rational and seven times it do not both have height below `7`. -/
theorem seven_le_height {t : ℚ} (ht : t ≠ 0) : 7 ≤ max (height t) (height (7 * t)) := by
  by_contra low
  rw [not_le, max_lt_iff] at low
  have hd : t.den < 7 := (max_lt_iff.mp low.1).2
  have hn : (7 * t).num.natAbs < 7 := (max_lt_iff.mp low.2).1
  have cross : ((7 * t).num : ℚ) * t.den = 7 * t.num * (7 * t).den := by
    have h1 := Rat.num_div_den t
    have h2 := Rat.num_div_den (7 * t)
    rw [div_eq_iff (by positivity)] at h1 h2
    rw [h2, h1]
    ring
  have cross' : (7 * t).num * t.den = 7 * t.num * (7 * t).den := by exact_mod_cast cross
  have dvd : (7 : ℤ) ∣ (7 * t).num * t.den := ⟨t.num * (7 * t).den, by rw [cross']; ring⟩
  rcases (by norm_num : Prime (7 : ℤ)).dvd_or_dvd dvd with h | h
  · have ne : (7 * t).num ≠ 0 := Rat.num_ne_zero.mpr (mul_ne_zero (by norm_num) ht)
    have := Int.natAbs_le_of_dvd_ne_zero h ne
    omega
  · have := Int.le_of_dvd (by exact_mod_cast t.den_pos) h
    omega

/-- Two patches share one edge: `R` copies it and the single jump row `D` compares the copies.
Patch `0` carries energy `7 x²` and no work, patch `1` the unit work and no energy. -/
def R : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.prod LinearMap.id LinearMap.id

def D : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ

def energy : BilinForm ℚ (ℚ × ℚ) :=
  (7 : ℚ) • (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)

def load : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ

theorem R_apply (v : ℚ) : R v = (v, v) := rfl

theorem energy_apply (x z : ℚ × ℚ) : energy x z = 7 * (x.1 * z.1) := rfl

/-- The cover is glued with a positive semidefinite energy. The only field of unit work is `1`, of
height one, and its copy balances with work covector and reaction `x ↦ 7 x` at energy `7`. Every
certificate passing the strict test at budget `0` has `y 1 = μ 1 = 7 q.1`, so `q.1` and `μ 1` do
not both have height below `7`. The theorem bounds neither height alone. -/
theorem reaction_height :
    energy.IsPosSemidef ∧ LinearMap.range R = LinearMap.ker D ∧
    (∀ v : ℚ, load (R v) = 1 ↔ v = 1) ∧ height 1 = 1 ∧ energy (R 1) (R 1) = 7 ∧
    (∀ x, energy (R 1) x = (7 : ℚ) * load x + 7 * D x) ∧
    ∀ (q : ℚ × ℚ) (y μ : ℚ →ₗ[ℚ] ℚ), (∀ x, energy q x = y (load x) + μ (D x)) →
      0 * energy q q < (y 1) ^ 2 → y 1 = μ 1 ∧ μ 1 = 7 * q.1 ∧
        7 ≤ max (height q.1) (height (μ 1)) := by
  refine ⟨⟨⟨fun x z => by simp only [energy_apply]; ring⟩,
      ⟨fun x => by rw [energy_apply]; exact mul_nonneg (by norm_num) (mul_self_nonneg _)⟩⟩,
    ?_, fun v => Iff.rfl, rfl, by rw [energy_apply, R_apply]; norm_num, fun x => ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, R_apply, D, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro same
      exact ⟨x.1, Prod.ext rfl same⟩
  · simp only [energy_apply, load, D, R_apply, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply]
    ring
  · intro q y μ balance strict
    have first := balance (1, 0)
    have second := balance (0, 1)
    simp only [energy_apply, load, D, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, mul_one, mul_zero, sub_zero, zero_sub, map_neg, map_zero,
      zero_add] at first second
    have hy : y 1 = μ 1 := by linarith
    refine ⟨hy, first.symm, ?_⟩
    have hq : q.1 ≠ 0 := fun zero => by
      rw [hy, ← first, zero, mul_zero] at strict
      norm_num at strict
    rw [← first]
    exact seven_le_height hq

end ReactionHeight

end Max.WhitneyPatchGraphCompletenessRegressions

/-- info: 'Max.WhitneyPatchGraphCompletenessRegressions.Ball.excluded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompletenessRegressions.Ball.excluded_iff

/-- info: 'Max.WhitneyPatchGraphCompletenessRegressions.Ball.certificate_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompletenessRegressions.Ball.certificate_instance

/-- info: 'Max.WhitneyPatchGraphCompletenessRegressions.Ball.minimizer_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompletenessRegressions.Ball.minimizer_certificate

/-- info: 'Max.WhitneyPatchGraphCompletenessRegressions.Ball.axisCycle_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompletenessRegressions.Ball.axisCycle_balanced

/-- info: 'Max.WhitneyPatchGraphCompletenessRegressions.Ball.tree_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompletenessRegressions.Ball.tree_incomplete

/-- info: 'Max.WhitneyPatchGraphCompletenessRegressions.ReactionHeight.reaction_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphCompletenessRegressions.ReactionHeight.reaction_height
