import Max.Whitney.StationaryRelation
import Max.Whitney.WhitneyPatchGraphCompleteness

/-! # Indefinite stationarity on declared seam graphs

`WhitneyPatchGraphSoundness.Balanced` certifies exclusion for positive semidefinite patch forms
through reduced charts. Its balance equation makes sense for any patch forms. `Stationary` is that
equation on full patch fields: patch `i` is stationary against one work covector `y` and the
signed reactions of its incident seams. No chart, sign or symmetry is assumed. The seam type is
finite throughout.

* `Stationary.balance`: the assembled equation `𝒜 x = ℬᵀ y + Dᵀ ρ` on every product field;
* `stationary_iff`: a product field is stationary against `y` on every matched product field if
  and only if some seam reactions make every patch stationary. This is
  `StationaryRelation.exists_reaction_iff` with the declared jump rows, split into seams by
  `WhitneyPatchGraphCompleteness.rowCovector_components` and into patches by
  `WhitneyPatchGraphCompleteness.local_of_rows`;
* `balanced_iff_stationary`: a chart certificate is `Balanced` if and only if its lifted field is
  `Stationary` with the same reactions, for any patch forms;
* `global_iff`: on a glued seam graph a restricted global field is stationary for the global form
  and work if and only if some seam reactions make it `Stationary`;
* `rel_iff`: on a glued seam graph the global port relation at `(b, y)` is realized if and only if
  some global field of work `b` restricts to a `Stationary` product field for some seam
  reactions. No sign hypothesis is used.
-/

namespace Max.StationaryGluing

set_option autoImplicit false

open LinearMap (BilinForm)
open PatchCurlChartSoundness (Chart)
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply)
open WhitneyPatchGraphSoundness (jump Matched mem_ker_jump trace reaction rowCovector Reactions
  reaction_sum restrict_matched matched_iff_restrict lifted Balanced)
open WhitneyPatchGraphTopology (Glued)

noncomputable section

variable {n : ℕ} {E F σ W : Type*} [Field F] [Fintype σ] [AddCommGroup W] [Module F W]
  (active : Fin (n + 1) → Set E) (left right : σ → Fin (n + 1))
  (A : (i : Fin (n + 1)) → BilinForm F (Local active F i))
  (work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W)

/-- Every patch field is stationary against the work covector `y` and the signed reactions of
the incident seams. This is the balance equation of `Balanced` on full patch fields. -/
structure Stationary (x : Fields active F) (ρ : Reactions (F := F) active left right)
    (y : W →ₗ[F] F) : Prop where
  station : ∀ i v, A i (x i) v =
    y (work i v) + reaction active left right ρ i (trace active left right i v)

variable {active left right A work}

/-- The assembled equation `𝒜 x = ℬᵀ y + Dᵀ ρ` on every product field, matched or not. -/
theorem Stationary.balance {x : Fields active F} {ρ : Reactions (F := F) active left right}
    {y : W →ₗ[F] F} (h : Stationary active left right A work x ρ y) (u : Fields active F) :
    chainForm active A x u =
      y (chainWork active work u) + rowCovector active left right ρ (jump active left right u) := by
  rw [chainForm_apply, chainWork_apply, map_sum, ← reaction_sum]
  simp only [h.station, Finset.sum_add_distrib]

variable (active left right A work)

/-- Stationarity tested on matched product fields is per-patch stationarity with seam reactions.
No sign, symmetry or dimension is assumed. -/
theorem stationary_iff (x : Fields active F) (y : W →ₗ[F] F) :
    (∀ u, Matched active left right u → chainForm active A x u = y (chainWork active work u)) ↔
      ∃ ρ, Stationary active left right A work x ρ y := by
  classical
  constructor
  · intro stationary
    obtain ⟨μ, balance⟩ := (StationaryRelation.exists_reaction_iff (chainForm active A)
      (chainWork active work) (jump active left right) x y).mp fun u hu =>
        stationary u ((mem_ker_jump active left right u).mp (LinearMap.mem_ker.mpr hu))
    refine ⟨fun s => μ ∘ₗ LinearMap.single F (fun s => WhitneyPatchGraphSoundness.seam active
      left right s → F) s, ⟨WhitneyPatchGraphCompleteness.local_of_rows active left right A work
      fun u => ?_⟩⟩
    rw [WhitneyPatchGraphCompleteness.rowCovector_components]
    exact balance u
  · rintro ⟨ρ, h⟩ u hu
    rw [h.balance, LinearMap.mem_ker.mp ((mem_ker_jump active left right u).mpr hu), map_zero,
      add_zero]

section Charts

variable {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))

/-- A chart certificate is balanced if and only if its lifted field is stationary with the same
reactions. No sign of the patch forms is used. -/
theorem balanced_iff_stationary (ρ : Reactions (F := F) active left right)
    (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F) :
    Balanced active left right c ρ z y ↔
      Stationary active left right A work (lifted active left right c z) ρ y :=
  ⟨fun h => ⟨fun i => ((c i).adjoint_iff (z i) y (reaction active left right ρ i)).mp
      (h.station i)⟩,
    fun h => ⟨fun i => ((c i).adjoint_iff (z i) y (reaction active left right ρ i)).mpr
      (h.station i)⟩⟩

end Charts

/-- On a glued seam graph, a restricted global field is stationary for the global form and work
if and only if some seam reactions make it `Stationary`. -/
theorem global_iff (glued : Glued left right active) (g₀ : E → F) (y : W →ₗ[F] F) :
    (∀ g, chainForm active A (restrict active g₀) (restrict active g) =
        y (chainWork active work (restrict active g))) ↔
      ∃ ρ, Stationary active left right A work (restrict active g₀) ρ y := by
  rw [← stationary_iff]
  constructor
  · intro global u hu
    obtain ⟨g, rfl⟩ := (matched_iff_restrict active left right glued u).mp hu
    exact global g
  · exact fun matched g => matched _ (restrict_matched active left right g)

/-- The port relation of the global form and work on a glued seam graph. A datum `b` and work
covector `y` are realized if and only if some global field with work `b` restricts to a
`Stationary` product field for some seam reactions. -/
theorem rel_iff (glued : Glued left right active) (b : W) (y : W →ₗ[F] F) :
    StationaryRelation.Rel ((chainForm active A).compl₁₂ (restrict active) (restrict active))
        ((chainWork active work).comp (restrict active)) b y ↔
      ∃ g₀, chainWork active work (restrict active g₀) = b ∧
        ∃ ρ, Stationary active left right A work (restrict active g₀) ρ y :=
  exists_congr fun g₀ => and_congr Iff.rfl (global_iff active left right A work glued g₀ y)

end

/--
info: 'Max.StationaryGluing.stationary_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stationary_iff

/--
info: 'Max.StationaryGluing.rel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rel_iff

end Max.StationaryGluing
