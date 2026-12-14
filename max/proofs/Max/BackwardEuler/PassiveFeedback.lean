import Max.Whitney.WorkCurlBudget
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Passive feedback with a singular internal equation

The child scattering map acts on an orthogonal sum of exterior and interior ports. A linear
interconnection returns the outgoing interior wave to the incoming side, preserving the
interior metric. Its sign and orientation are included in the return map.

A compatible lift gives a unique exterior response and pulls back the whole child slack
bilinear form. In finite interior dimension a lift always exists over the original ordered
field, including the rationals. The range of the internal defect is exactly the orthogonal
complement of its kernel. This also characterizes the admissible affine sources.
-/

namespace Max.PassiveFeedback

set_option autoImplicit false

open LinearMap (BilinForm)

variable {K E I V : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup I] [Module K I] [AddCommGroup V] [Module K V]

/-- The boundary metric splits into exterior and interior forms. -/
def productForm (A : BilinForm K E) (B : BilinForm K I) : BilinForm K (E × I) :=
  A.compl₁₂ (LinearMap.fst K E I) (LinearMap.fst K E I) +
    B.compl₁₂ (LinearMap.snd K E I) (LinearMap.snd K E I)

@[simp] theorem productForm_apply (A : BilinForm K E) (B : BilinForm K I) (v w : E × I) :
    productForm A B v w = A v.1 w.1 + B v.2 w.2 := rfl

/-- Equality of the metric pairings before and after a linear map. -/
def Preserves (B : BilinForm K V) (U : V →ₗ[K] V) : Prop :=
  ∀ v w, B (U v) (U w) = B v w

/-- The input pairing minus the output pairing. -/
def slack (B : BilinForm K V) (S : V →ₗ[K] V) : BilinForm K V :=
  B - B.compl₁₂ S S

@[simp] theorem slack_apply (B : BilinForm K V) (S : V →ₗ[K] V) (v w : V) :
    slack B S v w = B v w - B (S v) (S w) := rfl

/-- A symmetric metric with strictly positive energy on nonzero vectors. -/
structure IsMetric [LT K] (B : BilinForm K V) : Prop where
  symm : B.IsSymm
  pos : ∀ v, v ≠ 0 → 0 < B v v

/-- Child passivity in the prescribed block metric. -/
def Contractive [LE K] (A : BilinForm K E) (B : BilinForm K I)
    (S : E × I →ₗ[K] E × I) : Prop :=
  ∀ v, productForm A B (S v) (S v) ≤ productForm A B v v

/-- The internal wave meets the interconnection equation for exterior input `x`. -/
def Compatible (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) (x : E) (y : I) : Prop :=
  y = U (S (x, y)).2

/-- Every column of the supplied lift satisfies the feedback equation. -/
def IsLift (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) (Y : E →ₗ[K] I) : Prop :=
  ∀ x, Compatible S U x (Y x)

/-- The retained exterior part of the child response to a lifted incoming wave. -/
def parentMap (S : E × I →ₗ[K] E × I) (Y : E →ₗ[K] I) : E →ₗ[K] E :=
  LinearMap.fst K E I ∘ₗ S ∘ₗ LinearMap.id.prod Y

@[simp] theorem parentMap_apply (S : E × I →ₗ[K] E × I) (Y : E →ₗ[K] I) (x : E) :
    parentMap S Y x = (S (x, Y x)).1 := rfl

/-- The internal equation has left-hand side `(1 - U Sᵢᵢ) y`. -/
def feedbackDefect (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) : I →ₗ[K] I :=
  LinearMap.id - U ∘ₗ LinearMap.snd K E I ∘ₗ S ∘ₗ LinearMap.inr K E I

/-- The right-hand side of the internal equation is the return of the external drive. -/
def drive (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) : E →ₗ[K] I :=
  U ∘ₗ LinearMap.snd K E I ∘ₗ S ∘ₗ LinearMap.inl K E I

@[simp] theorem feedbackDefect_apply (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) (v : I) :
    feedbackDefect S U v = v - U (S (0, v)).2 := rfl

@[simp] theorem drive_apply (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) (x : E) :
    drive S U x = U (S (x, 0)).2 := rfl

variable {A : BilinForm K E} {B : BilinForm K I} {S : E × I →ₗ[K] E × I}
  {U : I →ₗ[K] I} {Y : E →ₗ[K] I} {x : E} {y y' : I}

private theorem return_split (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) (x : E) (y : I) :
    U (S (x, y)).2 = U (S (x, 0)).2 + U (S (0, y)).2 := by
  have split : (x, y) = (x, 0) + (0, y) := by simp
  calc
    U (S (x, y)).2 = U (S ((x, 0) + (0, y))).2 := congrArg (fun z => U (S z).2) split
    _ = _ := by rw [map_add, Prod.snd_add, map_add]

theorem compatible_iff : Compatible S U x y ↔ feedbackDefect S U y = drive S U x := by
  rw [Compatible, return_split S U, feedbackDefect_apply, drive_apply, sub_eq_iff_eq_add]

/-- The checked linear identity is the usual block feedback equation. -/
theorem isLift_iff : IsLift S U Y ↔ feedbackDefect S U ∘ₗ Y = drive S U :=
  ⟨fun h => LinearMap.ext fun x => compatible_iff.mp (h x),
    fun h x => compatible_iff.mpr (LinearMap.congr_fun h x)⟩

/-- Once a single solution is known, the full solution set is its translate of the hidden
kernel. -/
theorem compatible_iff_sub_mem_ker (hy' : Compatible S U x y') :
    Compatible S U x y ↔ y - y' ∈ LinearMap.ker (feedbackDefect S U) := by
  rw [compatible_iff, LinearMap.mem_ker, map_sub, compatible_iff.mp hy', sub_eq_zero]

/-- A linear internal observable is determined on a given nonempty solution set precisely
when it vanishes on every hidden mode. -/
theorem observable_at_iff (L : I →ₗ[K] V) (hy' : Compatible S U x y') :
    (∀ y, Compatible S U x y → L y = L y') ↔
      LinearMap.ker (feedbackDefect S U) ≤ LinearMap.ker L := by
  constructor
  · intro h k hk
    have sol : Compatible S U x (k + y') :=
      (compatible_iff_sub_mem_ker hy').mpr (by simpa only [add_sub_cancel_right] using hk)
    apply LinearMap.mem_ker.mpr
    simpa only [map_add, add_eq_right] using h (k + y') sol
  · intro h y hy
    have zero := LinearMap.mem_ker.mp (h ((compatible_iff_sub_mem_ker hy').mp hy))
    rwa [map_sub, sub_eq_zero] at zero

/-- The same kernel criterion characterizes observable uniqueness over all inputs. -/
theorem observable_unique_iff (S : E × I →ₗ[K] E × I) (U : I →ₗ[K] I) (L : I →ₗ[K] V) :
    (∀ (x : E) (y y' : I), Compatible S U x y → Compatible S U x y' → L y = L y') ↔
      LinearMap.ker (feedbackDefect S U) ≤ LinearMap.ker L := by
  have zero : Compatible S U 0 0 := compatible_iff.mpr (by rw [map_zero, map_zero])
  exact ⟨fun h => (observable_at_iff L zero).mp (fun y hy => h 0 y 0 hy zero),
    fun h _ _ _ hy hy' => (observable_at_iff L hy').mpr h _ hy⟩

/-- Internal powers cancel as a bilinear identity, including cross terms. -/
theorem slack_identity (hU : Preserves B U) (hY : IsLift S U Y) (x z : E) :
    slack A (parentMap S Y) x z = slack (productForm A B) S (x, Y x) (z, Y z) := by
  have internal : B (Y x) (Y z) = B (S (x, Y x)).2 (S (z, Y z)).2 :=
    (congrArg₂ (fun a b => B a b) (hY x) (hY z)).trans (hU _ _)
  simp only [slack_apply, parentMap_apply, productForm_apply, internal]
  ring

/-- Equality of forms giving the matrix pullback of the child slack by the graph of `Y`. -/
theorem slack_pullback (hU : Preserves B U) (hY : IsLift S U Y) :
    slack A (parentMap S Y) = (slack (productForm A B) S).compl₁₂
      (LinearMap.id.prod Y) (LinearMap.id.prod Y) :=
  LinearMap.ext fun x => LinearMap.ext fun z => slack_identity hU hY x z

/-- A lossless child and an isometric interconnection give a lossless parent. -/
theorem parent_lossless (hS : Preserves (productForm A B) S) (hU : Preserves B U)
    (hY : IsLift S U Y) : Preserves A (parentMap S Y) := by
  intro x z
  have h := slack_identity (A := A) hU hY x z
  rw [slack_apply, slack_apply, hS, sub_self, sub_eq_zero] at h
  exact h.symm

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem IsMetric.eq_zero_of_nonpos {G : BilinForm K V} (hG : IsMetric G) {v : V}
    (h : G v v ≤ 0) : v = 0 := by
  by_contra ne
  exact (hG.pos v ne).not_ge h

omit [IsStrictOrderedRing K] in
private theorem IsMetric.nondegenerate {G : BilinForm K V} (hG : IsMetric G) :
    G.Nondegenerate :=
  ⟨fun v h => hG.eq_zero_of_nonpos (h v).le, fun v h => hG.eq_zero_of_nonpos (h v).le⟩

/-- For a symmetric metric, checking preservation of quadratic energy for every vector is
equivalent to preserving all bilinear pairings. Polarization uses only field arithmetic. -/
theorem preserves_iff_energy {G : BilinForm K V} (hG : G.IsSymm) (T : V →ₗ[K] V) :
    Preserves G T ↔ ∀ v, G (T v) (T v) = G v v := by
  refine ⟨fun h v => h v v, fun h v w => ?_⟩
  have sum := h (v + w)
  simp only [map_add, LinearMap.add_apply, hG.eq w v, hG.eq (T w) (T v)] at sum
  linarith [h v, h w]

omit [IsStrictOrderedRing K] in
/-- With finitely many exterior ports the lossless parent is a bijective isometry. -/
theorem parent_bijective [FiniteDimensional K E] (hA : IsMetric A)
    (hS : Preserves (productForm A B) S) (hU : Preserves B U) (hY : IsLift S U Y) :
    Function.Bijective (parentMap S Y) := by
  have lossless := parent_lossless hS hU hY
  have inj : Function.Injective (parentMap S Y) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    have energy := lossless v v
    rw [LinearMap.mem_ker.mp hv, map_zero] at energy
    exact hA.eq_zero_of_nonpos energy.ge
  exact ⟨inj, LinearMap.surjective_of_injective inj⟩

/-- A passive child and an isometric interconnection give a passive parent. -/
theorem parent_contractive (hS : Contractive A B S) (hU : Preserves B U) (hY : IsLift S U Y)
    (x : E) : A (parentMap S Y x) (parentMap S Y x) ≤ A x x := by
  apply sub_nonneg.mp
  change 0 ≤ slack A (parentMap S Y) x x
  rw [slack_identity hU hY]
  exact sub_nonneg.mpr (hS (x, Y x))

/-- For an internal correction `k`, the exterior error energy is bounded by the internal
energy drop from `k` to `k - r`, where `r` is its feedback residual. -/
theorem defect_energy_bound (hS : Contractive A B S) (hU : Preserves B U) (k : I) :
    A (S (0, k)).1 (S (0, k)).1 ≤
      B k k - B (k - feedbackDefect S U k) (k - feedbackDefect S U k) := by
  rw [feedbackDefect_apply, sub_sub_cancel, hU]
  apply le_sub_iff_add_le.mpr
  simpa only [productForm_apply, map_zero, zero_add] using hS (0, k)

/-- Polarization gives the correction-residual pairing bound over the same ordered field. -/
theorem defect_pairing_bound (hB : B.IsSymm) (hS : Contractive A B S) (hU : Preserves B U)
    (k : I) :
    let r := feedbackDefect S U k
    A (S (0, k)).1 (S (0, k)).1 ≤ 2 * B k r - B r r := by
  let r := feedbackDefect S U k
  have expand : B (k - r) (k - r) = B k k - 2 * B k r + B r r := by
    simp only [map_sub, LinearMap.sub_apply, hB.eq r k]
    ring
  have bound := defect_energy_bound hS hU k
  change _ ≤ B k k - B (k - r) (k - r) at bound
  rw [expand] at bound
  change _ ≤ 2 * B k r - B r r
  linarith

private theorem hidden_output (hA : IsMetric A) (hS : Contractive A B S) (hU : Preserves B U)
    {k : I} (hk : k ∈ LinearMap.ker (feedbackDefect S U)) : (S (0, k)).1 = 0 := by
  apply hA.eq_zero_of_nonpos
  simpa only [LinearMap.mem_ker.mp hk, sub_zero, sub_self] using defect_energy_bound hS hU k

/-- Any two internal solutions yield exactly the same exterior outgoing wave. No dimension
bound and no inverse are needed for replay of a supplied lift. -/
theorem output_unique (hA : IsMetric A) (hS : Contractive A B S) (hU : Preserves B U)
    (hy : Compatible S U x y) (hy' : Compatible S U x y') : (S (x, y)).1 = (S (x, y')).1 := by
  have zero := hidden_output hA hS hU ((compatible_iff_sub_mem_ker hy').mp hy)
  have sub : (x, y) - (x, y') = (0, y - y') := by simp
  rw [← sub, map_sub, Prod.fst_sub, sub_eq_zero] at zero
  exact zero

/-- The graph of the checked parent map is the whole exterior relation obtained by hiding
the internal waves. -/
theorem response_iff (hA : IsMetric A) (hS : Contractive A B S) (hU : Preserves B U)
    (hY : IsLift S U Y) (x b : E) :
    (∃ y, Compatible S U x y ∧ (S (x, y)).1 = b) ↔ parentMap S Y x = b := by
  refine ⟨?_, fun hb => ⟨Y x, hY x, hb⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact output_unique hA hS hU (hY x) hy

private theorem slack_psd (hA : IsMetric A) (hB : IsMetric B) (hS : Contractive A B S) :
    (slack (productForm A B) S).IsPosSemidef where
  eq v w := by
    simp only [slack_apply, productForm_apply]
    rw [hA.symm.eq v.1, hB.symm.eq v.2, hA.symm.eq (S v).1, hB.symm.eq (S v).2]
  nonneg v := sub_nonneg.mpr (hS v)

/-- A fixed internal mode annihilates the difference between incoming and returned internal
waves, even when the exterior port is driven. -/
private theorem kernel_pairing (hA : IsMetric A) (hB : IsMetric B) (hS : Contractive A B S)
    (hU : Preserves B U) {k : I} (hk : k ∈ LinearMap.ker (feedbackDefect S U)) (v : E × I) :
    B k v.2 = B k (U (S v).2) := by
  have fixed : k = U (S (0, k)).2 := sub_eq_zero.mp (LinearMap.mem_ker.mp hk)
  have internal (w : I) : B (S (0, k)).2 w = B k (U w) := by
    calc
      _ = B (U (S (0, k)).2) (U w) := (hU _ _).symm
      _ = B k (U w) := congrArg (fun a => B a (U w)) fixed.symm
  have noOutput := hidden_output hA hS hU hk
  let Q := slack (productForm A B) S
  have zero : Q (0, k) (0, k) = 0 := by
    simp only [Q, slack_apply, productForm_apply, noOutput, map_zero, zero_add, internal,
      ← fixed, sub_self]
  have bound := WorkCurlBudget.pairing_sq_le_energy (slack_psd hA hB hS) (0, k) v
  change (Q (0, k) v) ^ 2 ≤ Q (0, k) (0, k) * Q v v at bound
  rw [zero, zero_mul] at bound
  have cross : Q (0, k) v = 0 := by nlinarith [sq_nonneg (Q (0, k) v)]
  simpa only [Q, slack_apply, productForm_apply, noOutput, map_zero, LinearMap.zero_apply,
    zero_add, internal, sub_eq_zero] using cross

/-- Over the original ordered field the attainable internal defects are precisely the vectors
orthogonal to every hidden mode. Rank-nullity is used only on the interior. -/
theorem range_feedbackDefect [FiniteDimensional K I] (hA : IsMetric A) (hB : IsMetric B)
    (hS : Contractive A B S) (hU : Preserves B U) :
    LinearMap.range (feedbackDefect S U) = B.orthogonal (LinearMap.ker (feedbackDefect S U)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y, rfl⟩ k hk
    change B k (feedbackDefect S U y) = 0
    rw [feedbackDefect_apply, map_sub, sub_eq_zero]
    exact kernel_pairing hA hB hS hU hk (0, y)
  · rw [B.finrank_orthogonal hB.nondegenerate]
    have rank := (feedbackDefect S U).finrank_range_add_finrank_ker
    omega

private theorem drive_mem_range [FiniteDimensional K I] (hA : IsMetric A) (hB : IsMetric B)
    (hS : Contractive A B S) (hU : Preserves B U) (x : E) :
    drive S U x ∈ LinearMap.range (feedbackDefect S U) := by
  rw [range_feedbackDefect hA hB hS hU]
  intro k hk
  have h := kernel_pairing hA hB hS hU hk (x, 0)
  exact h.symm.trans (map_zero (B k))

/-- A linear solution operator exists over the same field even when the internal equation is
singular. The exterior space may have arbitrary dimension. -/
theorem exists_lift [FiniteDimensional K I] (hA : IsMetric A) (hB : IsMetric B)
    (hS : Contractive A B S) (hU : Preserves B U) : ∃ Y : E →ₗ[K] I, IsLift S U Y := by
  let D := feedbackDefect S U
  let rhs := (drive S U).codRestrict (LinearMap.range D) (drive_mem_range hA hB hS hU)
  obtain ⟨Y, hY⟩ :=
    Module.projective_lifting_property D.rangeRestrict rhs D.surjective_rangeRestrict
  exact ⟨Y, fun x => compatible_iff.mpr (congrArg Subtype.val (LinearMap.congr_fun hY x))⟩

/-- An additive internal source is compatible exactly when it annihilates all hidden modes
under the metric. Exterior inputs impose no additional condition. -/
theorem source_compatible_iff [FiniteDimensional K I] (hA : IsMetric A) (hB : IsMetric B)
    (hS : Contractive A B S) (hU : Preserves B U) (x : E) (f : I) :
    (∃ y, y = U (S (x, y)).2 + f) ↔ ∀ k ∈ LinearMap.ker (feedbackDefect S U), B k f = 0 := by
  let R := LinearMap.range (feedbackDefect S U)
  have hx : drive S U x ∈ R := drive_mem_range hA hB hS hU x
  have eqn (y : I) : y = U (S (x, y)).2 + f ↔ feedbackDefect S U y = drive S U x + f := by
    rw [return_split, feedbackDefect_apply, drive_apply, sub_eq_iff_eq_add, add_right_comm]
  have mem : (∃ y, y = U (S (x, y)).2 + f) ↔ f ∈ R := by
    constructor
    · rintro ⟨y, hy⟩
      have h : drive S U x + f ∈ R := ⟨y, (eqn y).mp hy⟩
      exact (R.add_mem_iff_right hx).mp h
    · intro hf
      obtain ⟨y, hy⟩ := R.add_mem hx hf
      exact ⟨y, (eqn y).mpr hy⟩
  rw [mem]
  change f ∈ LinearMap.range (feedbackDefect S U) ↔ _
  rw [range_feedbackDefect hA hB hS hU]
  rfl

end Ordered

end Max.PassiveFeedback


/-- info: 'Max.PassiveFeedback.isLift_iff' depends on axioms:
    [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.isLift_iff

/-- info: 'Max.PassiveFeedback.compatible_iff_sub_mem_ker' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.compatible_iff_sub_mem_ker

/-- info: 'Max.PassiveFeedback.observable_at_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.observable_at_iff

/-- info: 'Max.PassiveFeedback.observable_unique_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.observable_unique_iff

/-- info: 'Max.PassiveFeedback.slack_identity' depends on axioms:
    [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.slack_identity

/-- info: 'Max.PassiveFeedback.slack_pullback' depends on axioms:
    [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.slack_pullback

/-- info: 'Max.PassiveFeedback.parent_lossless' depends on axioms:
    [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.parent_lossless

/-- info: 'Max.PassiveFeedback.preserves_iff_energy' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.preserves_iff_energy

/-- info: 'Max.PassiveFeedback.parent_bijective' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.parent_bijective

/-- info: 'Max.PassiveFeedback.parent_contractive' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.parent_contractive

/-- info: 'Max.PassiveFeedback.output_unique' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.output_unique

/-- info: 'Max.PassiveFeedback.response_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.response_iff

/-- info: 'Max.PassiveFeedback.range_feedbackDefect' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.range_feedbackDefect

/-- info: 'Max.PassiveFeedback.exists_lift' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.exists_lift

/-- info: 'Max.PassiveFeedback.source_compatible_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.source_compatible_iff

/-- info: 'Max.PassiveFeedback.defect_energy_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.defect_energy_bound

/-- info: 'Max.PassiveFeedback.defect_pairing_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.defect_pairing_bound
