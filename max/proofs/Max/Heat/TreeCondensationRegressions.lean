import Max.Heat.TreeCondensationTree
import Max.Whitney.WhitneyPatchTreeSoundness

/-! # Exact counterexamples for tree condensation

Ledger:
* H3 refuted: `ownership_raises`, `no_fixed_share`, `ownership_infeasible`. A work row whose
  edge support lies in the child still receives work from the hub cells touching the seam
  edge. Fixing the child's share by ownership raises the minimum from `1/5` to `1`, and no
  share fixed before the hub is known is exact for two hubs over the same child.
* H3' instance: `condensed_value`, the summary on (trace, work) recovers `1/5`.
* H7 proved: `reduced_admits_false_budget`, `global_min`, `fork_summary_value`. On the
  three-patch fork with one edge on both leaves and not on the root, seam matching is vacuous.
  The condensed value is `1` while every global field with work `1` has energy `2`.
-/

namespace Max.TreeCondensation.Regressions

open LinearMap (BilinForm)
open PartialQuad

set_option autoImplicit false

/-- The square of coordinate `i`. -/
def sq {n : ℕ} (i : Fin n) : BilinForm ℚ (Fin n → ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

@[simp] theorem sq_apply {n : ℕ} (i : Fin n) (x y : Fin n → ℚ) : sq i x y = x i * y i := rfl

theorem sq_psd {n : ℕ} (i : Fin n) : (sq i).IsPosSemidef :=
  ⟨⟨fun x y => mul_comm (x i) (y i)⟩, ⟨fun x => mul_self_nonneg (x i)⟩⟩

/-- Coordinate `i`. -/
abbrev coord {n : ℕ} (i : Fin n) : (Fin n → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i

section Split

/-! The hub has the seam edge `s`. Its child has `s` and an interior edge `u`. One work row
reads `s + u` on the child cells and `s` on the hub cells. -/

/-- Child coordinates `(s, u)`, energy `u²`, work `s + u`, parent trace `s`. -/
def child : PatchTree ℚ ℚ 1 :=
  .node 2 (ofForm (sq 1) (sq_psd 1)) (LinearMap.pi fun _ => coord 0)
    (coord 0 + coord 1) 0 Fin.elim0 (fun j => j.elim0) fun j => j.elim0

/-- Hub coordinate `s`, energy `c s²`, work `s`. -/
def hub (c : ℚ) (hc : 0 ≤ c) : PatchTree ℚ ℚ 0 :=
  .node 1 (ofForm (c • sq 0) ((sq_psd 0).smul hc)) 0 (coord 0) 1 (fun _ => 1)
    (fun _ => LinearMap.id) fun _ => child

theorem realizes_hub (c : ℚ) (hc : 0 ≤ c) (b e : ℚ) :
    Realizes (hub c hc) 0 b e ↔ ∃ s u : ℚ, 2 * s + u = b ∧ c * s ^ 2 + u ^ 2 = e := by
  simp only [hub, Realizes, HubOffers, Fin.sum_univ_one, Fin.forall_fin_one]
  simp only [child, realizes_leaf]
  constructor
  · rintro ⟨x, cc, es, -, -, ⟨hd, y, -, hup, hwy, hey⟩, hw, he⟩
    have hs : y 0 = x 0 := by
      simpa using congrFun (hup.trans hd.symm) 0
    refine ⟨x 0, y 1, ?_, ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.coe_proj, Function.eval] at hwy hw
      linarith
    · simp only [ofForm, sq_apply] at hey
      simp only [ofForm, LinearMap.smul_apply, sq_apply, smul_eq_mul] at he
      rw [← he, ← hey]
      ring
  · rintro ⟨s, u, hw, he⟩
    refine ⟨fun _ => s, fun _ => (fun _ => s, s + u), fun _ => u ^ 2, Submodule.mem_top, rfl,
      ⟨rfl, ![s, u], Submodule.mem_top, ?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i
      simp
    · simp
    · simp [ofForm, pow_two]
    · simp only [LinearMap.coe_proj, Function.eval]
      linarith
    · simp only [ofForm, LinearMap.smul_apply, sq_apply, smul_eq_mul]
      rw [← he]
      ring

/-- The exact minimum at work `1` with hub weight `c > 0` is `c / (c + 4)`. -/
theorem split_min (c : ℚ) (hc : 0 < c) :
    IsLeast {e | ∃ s u : ℚ, 2 * s + u = 1 ∧ c * s ^ 2 + u ^ 2 = e} (c / (c + 4)) := by
  have pos : 0 < c + 4 := by linarith
  refine ⟨⟨2 / (c + 4), c / (c + 4), ?_, ?_⟩, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rintro e ⟨s, u, hw, rfl⟩
    rw [div_le_iff₀ pos, show u = 1 - 2 * s by linarith]
    nlinarith [sq_nonneg ((c + 4) * s - 2)]

/-- With the child's share fixed at `a`, the hub carries `1 - a` and the fields are forced. -/
theorem fixed_share_value (c a : ℚ) :
    {e | ∃ s u : ℚ, s = 1 - a ∧ s + u = a ∧ c * s ^ 2 + u ^ 2 = e} =
      {c * (1 - a) ^ 2 + (2 * a - 1) ^ 2} := by
  ext e
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, u, rfl, hu, rfl⟩
    rw [show u = 2 * a - 1 by linarith]
  · rintro rfl
    exact ⟨1 - a, 2 * a - 1, rfl, by ring, rfl⟩

/-- A fixed share is exact only at `a = (c + 2) / (c + 4)`, which depends on the hub. -/
theorem fixed_share_exact_iff (c a : ℚ) (hc : 0 < c) :
    c * (1 - a) ^ 2 + (2 * a - 1) ^ 2 = c / (c + 4) ↔ a = (c + 2) / (c + 4) := by
  have ne : c + 4 ≠ 0 := by linarith
  have key : (c * (1 - a) ^ 2 + (2 * a - 1) ^ 2) * (c + 4) - c =
      ((c + 4) * a - (c + 2)) ^ 2 := by ring
  rw [eq_div_iff ne, eq_div_iff ne]
  constructor
  · intro h
    rw [h, sub_self] at key
    have := (pow_eq_zero_iff two_ne_zero).mp key.symm
    linarith
  · intro h
    rw [show (c + 4) * a - (c + 2) = 0 by linarith] at key
    norm_num at key
    linarith

/-- H3 refuted. The row's edge support lies in the child, so ownership hands the child the
whole work. The hub then carries none, and the value rises from `1/5` to `1`. -/
theorem ownership_raises :
    IsLeast {e | ∃ s u : ℚ, 2 * s + u = 1 ∧ 1 * s ^ 2 + u ^ 2 = e} (1 / 5) ∧
      IsLeast {e | ∃ s u : ℚ, s = 1 - 1 ∧ s + u = 1 ∧ 1 * s ^ 2 + u ^ 2 = e} 1 := by
  refine ⟨?_, ?_⟩
  · have h := split_min 1 one_pos
    rwa [show (1 : ℚ) / (1 + 4) = 1 / 5 by norm_num] at h
  · rw [fixed_share_value, show (1 : ℚ) * (1 - 1) ^ 2 + (2 * 1 - 1) ^ 2 = 1 by norm_num]
    exact isLeast_singleton

/-- H3 refuted for every allocation rule. No child share fixed before the hub is known is
exact for both hub weights `1` and `2`; the exact shares are `3/5` and `2/3`. -/
theorem no_fixed_share (a : ℚ) :
    1 * (1 - a) ^ 2 + (2 * a - 1) ^ 2 ≠ 1 / (1 + 4) ∨
      2 * (1 - a) ^ 2 + (2 * a - 1) ^ 2 ≠ 2 / (2 + 4) := by
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  have h₁ := (fixed_share_exact_iff 1 a one_pos).mp h.1
  have h₂ := (fixed_share_exact_iff 2 a two_pos).mp h.2
  rw [h₁] at h₂
  norm_num at h₂

/-- H3 refuted with zero energies: ownership makes matching infeasible. Two patches share
the seam edge `s` and both cells see it in the row. Splitting gives `s = 1/2` at zero
energy, while the hub's ownership share `0` forces `s = 0` on both sides. -/
theorem ownership_infeasible : (∃ s : ℚ, s + s = 1) ∧ ¬ ∃ s : ℚ, s = 0 ∧ s = 1 :=
  ⟨⟨1 / 2, by norm_num⟩, by rintro ⟨s, rfl, h⟩; norm_num at h⟩

/-- H3' corrected, instance. The condensed root value on the (trace, work) summaries is the exact
minimum `1/5`. -/
theorem condensed_value : (summary (hub 1 zero_le_one)).val (0, 1) = ((1 / 5 : ℚ) : WithTop ℚ) := by
  apply root_val_eq_of_isLeast
  have same : {e | Realizes (hub 1 zero_le_one) 0 1 e} =
      {e | ∃ s u : ℚ, 2 * s + u = 1 ∧ 1 * s ^ 2 + u ^ 2 = e} := by
    ext e
    exact realizes_hub 1 zero_le_one 1 e
  rw [same]
  have h := split_min 1 one_pos
  rwa [show (1 : ℚ) / (1 + 4) = 1 / 5 by norm_num] at h

end Split

section Siblings

open WhitneyPatchTreeTopology WhitneyPatchTreeSoundness WhitneyPatchChainSoundness

/-- One edge, on both leaves of the fork and not on the root. -/
def active : Fin 3 → Set Unit := fun i => {_e | i ≠ 0}

/-- Each leaf carries the square of its copy of the edge. -/
noncomputable def energy (i : Fin 3) : BilinForm ℚ (Local active ℚ i) :=
  if h : i ≠ 0 then
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj (⟨(), h⟩ : active i))
      (LinearMap.proj (⟨(), h⟩ : active i))
  else 0

/-- Only leaf `1` sees the work row. -/
noncomputable def work (i : Fin 3) : Local active ℚ i →ₗ[ℚ] ℚ :=
  if h : i = 1 then LinearMap.proj (⟨(), by simp [active, h]⟩ : active i) else 0

/-- The occurrence set of the edge is disconnected in the fork. -/
theorem not_running : ¬ RunningIntersection active Siblings.fork := by
  intro running
  apply Siblings.rejected
  have same : {i : Fin 3 | (i != 0) = true} = {i | () ∈ active i} := by
    ext i
    simp [active]
  rw [same]
  exact running ()

/-- Every seam of the fork is empty, so every patch family is matched. -/
theorem matched (x : Fields active ℚ) : Matched active Siblings.fork x := by
  intro j
  funext e
  exact absurd rfl (e.property.1 : Siblings.fork j ≠ 0)

private theorem energy_one (v : Local active ℚ 1) :
    energy 1 v v = v ⟨(), by simp [active]⟩ * v ⟨(), by simp [active]⟩ := by
  simp [energy]

private theorem energy_two (v : Local active ℚ 2) :
    energy 2 v v = v ⟨(), by simp [active]⟩ * v ⟨(), by simp [active]⟩ := by
  simp [energy]

private theorem global_work (g : Unit → ℚ) : chainWork active work (restrict active g) = g () := by
  simp [chainWork_apply, Fin.sum_univ_three, work, restrict]

private theorem global_energy (g : Unit → ℚ) :
    chainForm active energy (restrict active g) (restrict active g) = 2 * g () ^ 2 := by
  rw [chainForm_apply, Fin.sum_univ_three, energy_one, energy_two]
  simp [energy, restrict]
  ring

/-- H7, global side. Every global field with work `1` has energy `2`. -/
theorem global_min :
    IsLeast {e | ∃ g : Unit → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active energy (restrict active g) (restrict active g) = e} 2 := by
  refine ⟨⟨fun _ => 1, by rw [global_work], by rw [global_energy]; norm_num⟩, ?_⟩
  rintro e ⟨g, hw, rfl⟩
  rw [global_work] at hw
  rw [global_energy, hw]
  norm_num

/-- H7 proved. Without running intersection the seam-matched side admits budget `1` at work
`1`, but no global field meets it. So `global_primal_iff` fails without `admitted.running`. -/
theorem reduced_admits_false_budget :
    (∃ x : Fields active ℚ, Matched active Siblings.fork x ∧ chainWork active work x = 1 ∧
      chainForm active energy x x ≤ 1) ∧
    ¬ ∃ g : Unit → ℚ, chainWork active work (restrict active g) = 1 ∧
      chainForm active energy (restrict active g) (restrict active g) ≤ 1 := by
  refine ⟨⟨fun i _ => if i = 1 then 1 else 0, matched _, ?_, ?_⟩, ?_⟩
  · simp [chainWork_apply, Fin.sum_univ_three, work]
  · rw [chainForm_apply, Fin.sum_univ_three, energy_one, energy_two]
    simp [energy]
  · rintro ⟨g, hw, le⟩
    have := global_min.2 ⟨g, hw, rfl⟩
    linarith

/-- A leaf of the fork tree: one coordinate, energy its square. -/
def leaf (w : (Fin 1 → ℚ) →ₗ[ℚ] ℚ) : PatchTree ℚ ℚ 0 :=
  .node 1 (ofForm (sq 0) (sq_psd 0)) 0 w 0 Fin.elim0 (fun j => j.elim0) fun j => j.elim0

/-- The same fork as a patch tree: an empty root and two leaves on empty seams. -/
def forkTree : PatchTree ℚ ℚ 0 :=
  .node 0 0 0 0 2 (fun _ => 0) (fun _ => 0) ![leaf (LinearMap.proj 0), leaf 0]

theorem realizes_forkTree (b e : ℚ) :
    Realizes forkTree 0 b e ↔ ∃ x y : ℚ, x = b ∧ x ^ 2 + y ^ 2 = e := by
  simp only [forkTree, Realizes, HubOffers, Fin.sum_univ_two, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, leaf, realizes_leaf]
  constructor
  · rintro ⟨x, cc, es, -, -, ⟨⟨-, y₁, -, -, hw₁, he₁⟩, ⟨-, y₂, -, -, hw₂, he₂⟩⟩, hw, he⟩
    refine ⟨y₁ 0, y₂ 0, ?_, ?_⟩
    · simp only [LinearMap.coe_proj, Function.eval, LinearMap.zero_apply] at hw₁ hw₂ hw
      linarith
    · simp only [ofForm, sq_apply] at he₁ he₂
      simp only [PartialQuad.form_zero, LinearMap.zero_apply] at he
      rw [← he, ← he₁, ← he₂]
      ring
  · rintro ⟨x, y, rfl, he⟩
    refine ⟨0, ![(0, x), (0, 0)], ![x ^ 2, y ^ 2], Submodule.mem_top, rfl,
      ⟨⟨rfl, fun _ => x, Submodule.mem_top, rfl, rfl, by simp [ofForm, pow_two]⟩,
        ⟨rfl, fun _ => y, Submodule.mem_top, rfl, rfl, by simp [ofForm, pow_two]⟩⟩, ?_, ?_⟩
    · simp
    · simp [← he]

/-- H7 proved, condensed side. The leaf-to-root summary of the fork reports `1` at work `1`. -/
theorem fork_summary_value : (summary forkTree).val (0, 1) = ((1 : ℚ) : WithTop ℚ) := by
  apply root_val_eq_of_isLeast
  refine ⟨(realizes_forkTree 1 1).mpr ⟨1, 0, rfl, by norm_num⟩, ?_⟩
  intro e he
  obtain ⟨x, y, rfl, rfl⟩ := (realizes_forkTree 1 e).mp he
  nlinarith [sq_nonneg y]

end Siblings

end Max.TreeCondensation.Regressions

/-- info: 'Max.TreeCondensation.Regressions.ownership_raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.ownership_raises

/-- info: 'Max.TreeCondensation.Regressions.no_fixed_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.no_fixed_share

/-- info: 'Max.TreeCondensation.Regressions.condensed_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.condensed_value

/-- info: 'Max.TreeCondensation.Regressions.not_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.not_running

/-- info: 'Max.TreeCondensation.Regressions.reduced_admits_false_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.reduced_admits_false_budget

/-- info: 'Max.TreeCondensation.Regressions.fork_summary_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.fork_summary_value
