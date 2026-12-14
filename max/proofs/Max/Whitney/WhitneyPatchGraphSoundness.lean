import Max.Arithmetic.ExclusionCompleteness
import Max.Whitney.WhitneyPatchTreeSoundness
import Max.Whitney.WhitneyPatchGraphTopology

/-! Assembly of stationary Whitney patch charts on an arbitrary declared seam list. Seam `s`
compares the copies of each shared edge on `left s` and `right s`. Seam equalities
characterize restrictions of one global field exactly when every occurrence graph is
preconnected. Exclusion needs only `Balanced`: local stationarity against one covector on the
original work space and the signed reactions of incident seams. It needs no rooted order, no
connectivity and no matched adjoint. -/

namespace Max.WhitneyPatchGraphSoundness

open LinearMap (BilinForm)
open PatchCurlChartSoundness WorkCurlCondensation
open WhitneyPatchChainSoundness (Local Fields restrict chainForm chainForm_apply chainWork
  chainWork_apply chainForm_isPosSemidef)
open WhitneyPatchGraphTopology (graph graph_adj Linked Glued occurrenceGraph)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E F σ : Type*} [Field F] (active : Fin (n + 1) → Set E)
  (left right : σ → Fin (n + 1))

/-- Seam `s` holds the edges shared by its two declared patches. -/
def seam (s : σ) : Set E := active (left s) ∩ active (right s)

def leftSeam (s : σ) : Local active F (left s) →ₗ[F] (seam active left right s → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1⟩

def rightSeam (s : σ) : Local active F (right s) →ₗ[F] (seam active left right s → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.2⟩

def Matched (x : Fields active F) : Prop :=
  ∀ s, leftSeam active left right s (x (left s)) = rightSeam active left right s (x (right s))

/-- One row per shared edge of each declared seam: the left copy minus the right copy. -/
def jump : Fields active F →ₗ[F] ((s : σ) → seam active left right s → F) :=
  LinearMap.pi fun s => (leftSeam active left right s).comp (LinearMap.proj (left s)) -
    (rightSeam active left right s).comp (LinearMap.proj (right s))

theorem mem_ker_jump (x : Fields active F) :
    x ∈ LinearMap.ker (jump active left right) ↔ Matched active left right x := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem restrict_matched (g : E → F) : Matched active left right (restrict active g) :=
  fun _ => rfl

/-- Each row compares two copies of one global edge. -/
theorem jump_restrict : (jump active left right).comp (restrict (F := F) active) = 0 :=
  LinearMap.ext fun g =>
    (mem_ker_jump active left right _).mpr (restrict_matched active left right g)

/-- Equality propagates along every declared seam inside the occurrence set of an edge. -/
theorem equal_on_occurrences (glued : Glued left right active) {x : Fields active F}
    (agree : Matched active left right x) {e : E} {i k : Fin (n + 1)}
    (hi : e ∈ active i) (hk : e ∈ active k) : x i ⟨e, hi⟩ = x k ⟨e, hk⟩ := by
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (glued e ⟨i, hi⟩ ⟨k, hk⟩)
  suffices along : ∀ v : {i | e ∈ active i},
      Relation.ReflTransGen (occurrenceGraph left right active e).Adj ⟨i, hi⟩ v →
        x i ⟨e, hi⟩ = x v ⟨e, v.2⟩ from along _ path
  intro v walk
  induction walk with
  | refl => rfl
  | @tail u w _ adj ih =>
    obtain ⟨u, hu⟩ := u
    obtain ⟨w, hw⟩ := w
    refine ih.trans ?_
    have adj : (graph left right).Adj u w := adj
    rcases (graph_adj left right).mp adj with ⟨-, ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩⟩
    · exact congrFun (agree s) (⟨e, hu, hw⟩ : seam active left right s)
    · exact (congrFun (agree s) (⟨e, hw, hu⟩ : seam active left right s)).symm

/-- On glued covers the restriction range is the kernel of the declared jumps, even if the
ambient edge type includes unused IDs. -/
theorem range_restrict_eq_ker (glued : Glued left right active) :
    LinearMap.range (restrict (F := F) active) = LinearMap.ker (jump active left right) := by
  classical
  ext x
  rw [mem_ker_jump]
  constructor
  · rintro ⟨g, rfl⟩
    exact restrict_matched active left right g
  · intro agree
    let g (e : E) : F := if occ : ∃ i, e ∈ active i then
      x occ.choose ⟨e, occ.choose_spec⟩ else 0
    refine ⟨g, ?_⟩
    funext i e
    change g e.val = x i e
    have occ : ∃ j, e.val ∈ active j := ⟨i, e.property⟩
    simpa only [g, dif_pos occ] using
      equal_on_occurrences active left right glued agree occ.choose_spec e.property

/-- A split occurrence graph carries a matched product field with no global preimage: one on
the copies of the edge reachable from a chosen occurrence, zero on every other coordinate. -/
theorem exists_matched_not_restrict {e : E}
    (split : ¬ (occurrenceGraph left right active e).Preconnected) :
    ∃ x : Fields active F, Matched active left right x ∧ ¬ ∃ g, restrict active g = x := by
  classical
  simp only [SimpleGraph.Preconnected, not_forall] at split
  obtain ⟨u, v, apart⟩ := split
  let G := occurrenceGraph left right active e
  let near (i : Fin (n + 1)) : Prop := ∃ hi : e ∈ active i, G.Reachable u ⟨i, hi⟩
  let x : Fields active F := fun i a => if a.val = e ∧ near i then 1 else 0
  refine ⟨x, fun s => funext fun a => ?_, ?_⟩
  · obtain ⟨a, hl, hr⟩ := a
    change x (left s) ⟨a, hl⟩ = x (right s) ⟨a, hr⟩
    by_cases same : a = e
    · subst same
      have link : G.Reachable ⟨left s, hl⟩ ⟨right s, hr⟩ := by
        by_cases loop : left s = right s
        · have : (⟨left s, hl⟩ : {i | a ∈ active i}) = ⟨right s, hr⟩ := Subtype.ext loop
          rw [this]
        · exact SimpleGraph.Adj.reachable
            ((graph_adj left right).mpr ⟨loop, Or.inl ⟨s, rfl, rfl⟩⟩)
      have iff : near (left s) ↔ near (right s) :=
        ⟨fun ⟨_, r⟩ => ⟨hr, r.trans link⟩, fun ⟨_, r⟩ => ⟨hl, r.trans link.symm⟩⟩
      simp only [x, true_and, iff]
    · simp only [x, same, false_and, if_false]
  · rintro ⟨g, hg⟩
    have at_u := congrFun (congrFun hg u.1) ⟨e, u.2⟩
    have at_v := congrFun (congrFun hg v.1) ⟨e, v.2⟩
    have hu : near u.1 := ⟨u.2, SimpleGraph.Reachable.refl _⟩
    have hv : ¬ near v.1 := fun ⟨_, r⟩ => apart r
    simp only [x, true_and, hu, hv, if_true, if_false] at at_u at_v
    exact one_ne_zero (at_u.symm.trans at_v)

/-- Gluing is exact both ways: seam equalities cut out the restrictions of one global field if
and only if every occurrence graph is preconnected. -/
theorem range_restrict_eq_ker_iff :
    LinearMap.range (restrict (F := F) active) = LinearMap.ker (jump active left right) ↔
      Glued left right active := by
  refine ⟨fun eq e => ?_, range_restrict_eq_ker active left right⟩
  by_contra split
  obtain ⟨x, hm, hx⟩ := exists_matched_not_restrict (F := F) active left right split
  exact hx (LinearMap.mem_range.mp (eq ▸ (mem_ker_jump active left right x).mpr hm))

theorem matched_iff_restrict (glued : Glued left right active) (x : Fields active F) :
    Matched active left right x ↔ ∃ g, restrict active g = x := by
  rw [← mem_ker_jump, ← range_restrict_eq_ker active left right glued, LinearMap.mem_range]

/-- The pointwise form of exact gluing. -/
theorem matched_iff_restrict_iff :
    (∀ x : Fields active F, Matched active left right x ↔ ∃ g, restrict active g = x) ↔
      Glued left right active := by
  rw [← range_restrict_eq_ker_iff (F := F) active left right, SetLike.ext_iff]
  simp only [LinearMap.mem_range, mem_ker_jump]
  exact ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩

/-- If every global ID is used, a matched field has exactly one global preimage. -/
theorem existsUnique_global (glued : Glued left right active) (cover : ∀ e, ∃ i, e ∈ active i)
    {x : Fields active F} (agree : Matched active left right x) :
    ∃! g, restrict active g = x := by
  obtain ⟨g, rfl⟩ := (matched_iff_restrict active left right glued x).mp agree
  refine ⟨g, rfl, fun f hf => funext fun e => ?_⟩
  obtain ⟨i, he⟩ := cover e
  exact congrFun (congrFun hf i) ⟨e, he⟩

/-- The chart keeps each edge of an incident seam once, however many seams share it. -/
def boundary (i : Fin (n + 1)) : Set E :=
  {e | e ∈ active i ∧ ∃ s : σ, (i = left s ∨ i = right s) ∧ e ∈ seam active left right s}

def trace (i : Fin (n + 1)) : Local active F i →ₗ[F] (boundary active left right i → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, e.property.1⟩

/-- Seam `s` reads its edges from the retained trace at either end. -/
def port (i : Fin (n + 1)) (s : σ) (side : i = left s ∨ i = right s) :
    (boundary active left right i → F) →ₗ[F] (seam active left right s → F) :=
  LinearMap.funLeft F F fun e => ⟨e.val, by
    rcases side with rfl | rfl
    exacts [e.property.1, e.property.2], s, side, e.property⟩

variable {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {A : (i : Fin (n + 1)) → BilinForm F (Local active F i)}
  {work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W}
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  (c : ∀ i, Chart (A i) (trace active left right i) (work i) (P i))

def lifted (s : (i : Fin (n + 1)) → S i) : Fields active F := fun i => (c i).lift (s i)

def reducedEnergy (s : (i : Fin (n + 1)) → S i) : F :=
  ∑ i, (c i).sectionOf.reducedForm (s i) (s i)

theorem energy_lifted (s : (i : Fin (n + 1)) → S i) :
    chainForm active A (lifted active left right c s) (lifted active left right c s) =
      reducedEnergy active left right c s := by
  rw [chainForm_apply]
  rfl

/-- Chart projection preserves every seam trace, at any number of incident seams. -/
theorem matched_project {x : Fields active F} (agree : Matched active left right x) :
    Matched active left right (lifted active left right c fun i => P i (x i)) := by
  intro s
  let t := fun i => trace active left right i (x i)
  calc
    _ = port active left right (left s) s (Or.inl rfl) (t (left s)) :=
      congrArg (port active left right (left s) s (Or.inl rfl)) ((c (left s)).traceFactor _).symm
    _ = port active left right (right s) s (Or.inr rfl) (t (right s)) := agree s
    _ = _ := congrArg (port active left right (right s) s (Or.inr rfl))
      ((c (right s)).traceFactor _)

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- On a glued seam graph, one global coefficient vector realizes the prescribed total work
within budget exactly when compatible reduced chart vectors do. -/
theorem global_primal_iff (glued : Glued left right active)
    (psd : ∀ i, (A i).IsPosSemidef) (b : W) (budget : F) :
    (∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget) ↔
    ∃ s, Matched active left right (lifted active left right c s) ∧
      chainWork active work (lifted active left right c s) = b ∧
      reducedEnergy active left right c s ≤ budget := by
  constructor
  · rintro ⟨g, hw, he⟩
    let x := restrict active g
    refine ⟨fun i => P i (x i),
      matched_project active left right c (restrict_matched active left right g), ?_, ?_⟩
    · rw [← hw, chainWork_apply, chainWork_apply]
      exact Finset.sum_congr rfl fun i _ => ((c i).workFactor (x i)).symm
    · exact (Finset.sum_le_sum fun i _ => (c i).sectionOf.minimal (psd i) (x i)).trans
        ((chainForm_apply active A x x) ▸ he)
  · rintro ⟨s, hm, hw, he⟩
    obtain ⟨g, hg⟩ := (matched_iff_restrict active left right glued _).mp hm
    exact ⟨g, by simpa only [hg] using hw, by simpa only [hg, energy_lifted] using he⟩

end Ordered

/-- Each seam has its own covector on the common, globally oriented trace. -/
abbrev Reactions := (s : σ) → (seam active left right s → F) →ₗ[F] F

variable [Fintype σ] (ρ : Reactions (F := F) active left right)

/-- Seam `s` acts positively on `left s` and negatively on `right s`. A patch sums the
reactions of all incident seams on its single retained boundary trace. -/
def reaction (i : Fin (n + 1)) : (boundary active left right i → F) →ₗ[F] F :=
  ∑ s, ((if h : i = left s then (ρ s).comp (port active left right i s (Or.inl h)) else 0) -
    if h : i = right s then (ρ s).comp (port active left right i s (Or.inr h)) else 0)

/-- The seam covectors as one functional on all jump rows. -/
def rowCovector : ((s : σ) → seam active left right s → F) →ₗ[F] F :=
  ∑ s, (ρ s).comp (LinearMap.proj s)

private theorem dite_zero_apply {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N]
    [Module F N] {p : Prop} [Decidable p] (f : p → M →ₗ[F] N) (v : M) :
    (if h : p then f h else 0) v = if h : p then f h v else 0 := by
  split_ifs <;> rfl

/-- The patch reactions on the traces are the seam covectors on the jumps, for every product
field, matched or not. This is the transpose identity `xᵀ Dᵀ λ = λᵀ D x`. -/
theorem reaction_sum (x : Fields active F) :
    ∑ i, reaction active left right ρ i (trace active left right i (x i)) =
      rowCovector active left right ρ (jump active left right x) := by
  simp only [reaction, rowCovector, LinearMap.sum_apply, LinearMap.sub_apply, dite_zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_dite_eq', Finset.sum_dite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  rw [← map_sub]
  rfl

/-- In the patch sum, each seam meets its left end once and its right end once. Cancellation
uses trace agreement separately on each seam, so repeated and redundant seams are allowed. -/
theorem reactions_telescope {x : Fields active F} (agree : Matched active left right x) :
    ∑ i, reaction active left right ρ i (trace active left right i (x i)) = 0 := by
  rw [reaction_sum, LinearMap.mem_ker.mp ((mem_ker_jump active left right x).mpr agree), map_zero]

/-! Exclusion from balance alone, first over abstract rows. -/

namespace Rows

variable {V X Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [LinearOrder F] [IsStrictOrderedRing F]

/-- Strict exclusion from a balanced adjoint. `R` copies a global field into the product space;
`rows` says each jump row compares two copies of one global edge; `energy` and `work` say that
ownership is disjoint, so the product energy and work pull back to the global ones; `y` acts on
the original work space. The adjoint `q` need not satisfy `D q = 0`. -/
theorem excludes (R : V →ₗ[F] X) (D : X →ₗ[F] Y) (𝒜 : BilinForm F X) (ℬ : X →ₗ[F] W)
    (Aglobal : BilinForm F V) (T : V →ₗ[F] W) (rows : D.comp R = 0)
    (energy : ∀ v, Aglobal v v = 𝒜 (R v) (R v)) (work : ∀ v, T v = ℬ (R v))
    (psd : 𝒜.IsPosSemidef) {q : X} {y : W →ₗ[F] F} {μ : Y →ₗ[F] F}
    (balance : ∀ x, 𝒜 q x = y (ℬ x) + μ (D x)) {b : W} {budget : F}
    (strict : budget * 𝒜 q q < (y b)^2) : ¬ ∃ v, T v = b ∧ Aglobal v v ≤ budget :=
  fun ⟨v, hw, he⟩ => ExclusionCompleteness.Rows.excludes R D 𝒜 ℬ rows psd balance strict
    ⟨v, (work v).symm.trans hw, (energy v).symm.trans_le he⟩

end Rows

/-! The two premises dropped from the adjoint, rooted parents and matching, are not needed. The
row and ownership premises are: each toy below satisfies every other premise. -/

namespace CrossedRow

/-- Two global edges in one patch, and one row comparing different edges. -/
def R : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.id
def D : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
def energy : BilinForm ℚ (ℚ × ℚ) := 0
def load : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
def covector : ℚ →ₗ[ℚ] ℚ := LinearMap.id
def reactions : ℚ →ₗ[ℚ] ℚ := -LinearMap.id

/-- Zero adjoint, unit work covector and reaction `-1` balance every coordinate and pass the
strict test at every budget, yet unit work is realized at zero energy. -/
theorem false_infeasibility :
    D.comp R ≠ 0 ∧ energy.IsPosSemidef ∧
      (∀ x, energy 0 x = covector (load x) + reactions (D x)) ∧
      (∀ budget : ℚ, budget * energy 0 0 < (covector 1)^2) ∧
      ∃ v, load (R v) = 1 ∧ energy (R v) (R v) ≤ 0 := by
  refine ⟨fun h => ?_, ⟨⟨fun _ _ => rfl⟩, ⟨fun _ => le_rfl⟩⟩, fun x => ?_, fun _ => ?_,
    ⟨(1, 0), ?_, ?_⟩⟩
  · have := LinearMap.congr_fun h (1, 0)
    norm_num [D, R] at this
  · simp [energy, load, D, covector, reactions]
  · norm_num [energy, covector]
  · norm_num [load, R]
  · simp [energy]

end CrossedRow

namespace DoubleOwnership

/-- One global edge. Patch `0` owns a cell with curl energy and no work, patch `1` a cell with
work and no energy, and patch `2` repeats the cell of patch `0`. -/
def R : ℚ →ₗ[ℚ] (Fin 3 → ℚ) := LinearMap.pi fun _ => LinearMap.id

private def coordinate (i : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i

/-- Two rows, each comparing two copies of the one edge. -/
def D : (Fin 3 → ℚ) →ₗ[ℚ] ℚ × ℚ :=
  (coordinate 0 - coordinate 1).prod (coordinate 0 - coordinate 2)

def energy : BilinForm ℚ (Fin 3 → ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (coordinate 0) (coordinate 0) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (coordinate 2) (coordinate 2)

def load : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := coordinate 1

/-- The true cell energy, counted once. -/
def trueEnergy : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ

def reactions : ℚ × ℚ →ₗ[ℚ] ℚ := (2 : ℚ) • LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
def covector : ℚ →ₗ[ℚ] ℚ := (2 : ℚ) • LinearMap.id

private theorem square_posSemidef (i : Fin 3) : LinearMap.BilinForm.IsPosSemidef
    ((LinearMap.mul ℚ ℚ).compl₁₂ (coordinate i) (coordinate i) : BilinForm ℚ (Fin 3 → ℚ)) :=
  ⟨⟨fun x y => by simp [coordinate, mul_comm]⟩,
    ⟨fun x => by simpa [coordinate] using mul_self_nonneg (x i)⟩⟩

/-- Counting the energetic cell twice doubles the energy at unit work, from `1` to `2`. A
balanced adjoint on the doubled product, valid in every other premise, excludes budget `1`,
which the true problem admits. -/
theorem false_exclusion :
    D.comp R = 0 ∧ energy.IsPosSemidef ∧
      (∀ x, energy (fun _ => 1) x = covector (load x) + reactions (D x)) ∧
      (1 : ℚ) * energy (fun _ => 1) (fun _ => 1) < (covector 1)^2 ∧
      (∃ v, load (R v) = 1 ∧ trueEnergy v v ≤ 1) ∧
      ¬ ∀ v, trueEnergy v v = energy (R v) (R v) := by
  refine ⟨LinearMap.ext fun v => ?_,
    LinearMap.BilinForm.IsPosSemidef.add (square_posSemidef 0) (square_posSemidef 2),
    fun x => ?_, ?_, ⟨1, ?_, ?_⟩, fun h => ?_⟩
  · simp [D, R, coordinate]
  · simp [energy, load, reactions, covector, D, coordinate]
    ring
  · norm_num [energy, coordinate, covector]
  · simp [load, R, coordinate]
  · norm_num [trueEnergy]
  · have := h 1
    norm_num [trueEnergy, energy, R, coordinate] at this

end DoubleOwnership

/-- Balance alone: one covector on the original work space and the signed incident reactions
at every patch. No rooted order, connectivity or matching of the adjoint is required. -/
structure Balanced (z : (i : Fin (n + 1)) → S i) (y : W →ₗ[F] F) : Prop where
  station : ∀ i q, (c i).sectionOf.reducedForm (z i) q =
    y (work i ((c i).lift q)) +
      reaction active left right ρ i (trace active left right i ((c i).lift q))

namespace Balanced

variable {c ρ} {z : (i : Fin (n + 1)) → S i} {y : W →ₗ[F] F}

/-- A checker may test the balance on each retained basis row. -/
theorem ofBasis {I : Fin (n + 1) → Type*} (basis : ∀ i, Module.Basis (I i) F (S i))
    (symm : ∀ i, (A i).IsSymm)
    (rows : ∀ i a, (c i).sectionOf.reducedForm (basis i a) (z i) =
      y (work i ((c i).lift (basis i a))) +
        reaction active left right ρ i (trace active left right i ((c i).lift (basis i a)))) :
    Balanced active left right c ρ z y := by
  refine ⟨fun i => ?_⟩
  have eq : (c i).sectionOf.reducedForm (z i) = (y.comp (work i) +
      (reaction active left right ρ i).comp (trace active left right i)).comp (c i).lift := by
    apply (basis i).ext
    intro a
    exact ((symm i).eq _ _).trans (rows i a)
  exact LinearMap.congr_fun eq

variable (h : Balanced active left right c ρ z y)
include h

/-- Reduced stationarity implies local balance on every full-patch variation. -/
theorem full_local (i : Fin (n + 1)) (v : Local active F i) :
    A i ((c i).lift (z i)) v =
      y (work i v) + reaction active left right ρ i (trace active left right i v) :=
  ((c i).adjoint_iff (z i) y (reaction active left right ρ i)).mp (h.station i) v

/-- The assembled equation `𝒜 q = ℬᵀ y + Dᵀ λ` on every product field. -/
theorem balance (x : Fields active F) :
    chainForm active A (lifted active left right c z) x =
      y (chainWork active work x) + rowCovector active left right ρ (jump active left right x) := by
  rw [chainForm_apply, chainWork_apply, map_sum, ← reaction_sum]
  simp only [lifted, h.full_local, Finset.sum_add_distrib]

/-- The adjoint identity on every global variation. -/
theorem equilibrated : WorkCurlBudget.Equilibrated (chainForm active A) (restrict active)
    ((chainWork active work).comp (restrict active)) (lifted active left right c z) y := by
  intro g
  rw [h.balance, LinearMap.comp_apply,
    LinearMap.mem_ker.mp ((mem_ker_jump active left right _).mpr
      (restrict_matched active left right g)), map_zero, add_zero]

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F] (psd : ∀ i, (A i).IsPosSemidef)
include psd

/-- Strict exclusion: the abstract row theorem with `R = restrict`, `D = jump`. -/
theorem excludes (b : W) (budget : F)
    (strict : budget * reducedEnergy active left right c z < (y b)^2) :
    ¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget :=
  Rows.excludes (restrict active) (jump active left right) (chainForm active A)
    (chainWork active work) ((chainForm active A).compl₁₂ (restrict active) (restrict active))
    ((chainWork active work).comp (restrict active)) (jump_restrict active left right)
    (fun _ => rfl) (fun _ => rfl) (chainForm_isPosSemidef active psd) h.balance
    ((energy_lifted active left right c z).symm ▸ strict)

theorem lower_product {g : E → F} {b : W} (hw : chainWork active work (restrict active g) = b) :
    (y b)^2 ≤ reducedEnergy active left right c z *
      chainForm active A (restrict active g) (restrict active g) :=
  (energy_lifted active left right c z) ▸
    WorkCurlBudget.lower_product (chainForm_isPosSemidef active psd) (h.equilibrated) hw

/-- At zero dual energy, a nonzero signed pairing excludes this work at every budget. -/
theorem zero_energy_work_infeasible {b : W} (zero : reducedEnergy active left right c z = 0)
    (pairing : y b ≠ 0) : ¬ ∃ g : E → F, chainWork active work (restrict active g) = b :=
  WorkCurlBudget.work_infeasible_of_zero_energy (chainForm_isPosSemidef active psd)
    h.equilibrated ((energy_lifted active left right c z).trans zero) pairing

/-- Matching positive-energy bounds certify the attained global minimum on the full work fiber. -/
theorem least_energy {g : E → F} {b : W} (hw : chainWork active work (restrict active g) = b)
    (pos : 0 < reducedEnergy active left right c z)
    (matched : (y b)^2 = reducedEnergy active left right c z *
      chainForm active A (restrict active g) (restrict active g)) :
    IsLeast {e : F | ∃ f : E → F, chainWork active work (restrict active f) = b ∧
        chainForm active A (restrict active f) (restrict active f) = e}
      ((y b)^2 / reducedEnergy active left right c z) := by
  rw [← energy_lifted active left right c z] at pos matched ⊢
  exact WorkCurlBudget.least_energy_of_matching_bounds (chainForm_isPosSemidef active psd)
    h.equilibrated hw pos matched

end Ordered
end Balanced
end

/-! Rooted trees are the seam lists `(parent j, j.succ)`. Seams, jumps, traces and reactions are
the tree file's by definition, so legacy certificates keep their meaning. -/

namespace Tree

open WhitneyPatchTreeTopology (Admitted)

variable {n : ℕ} {E F : Type*} [Field F] (active : Fin (n + 1) → Set E)
  (parent : Fin n → Fin (n + 1))

theorem seam_eq (j : Fin n) :
    seam active parent Fin.succ j = WhitneyPatchTreeSoundness.seam active parent j := rfl

theorem matched_iff (x : Fields active F) :
    Matched active parent Fin.succ x ↔ WhitneyPatchTreeSoundness.Matched active parent x :=
  Iff.rfl

theorem jump_eq :
    jump (F := F) active parent Fin.succ = WhitneyPatchTreeSoundness.jump active parent := rfl

theorem boundary_eq (i : Fin (n + 1)) :
    boundary active parent Fin.succ i = WhitneyPatchTreeSoundness.boundary active parent i := rfl

theorem trace_eq (i : Fin (n + 1)) :
    trace (F := F) active parent Fin.succ i = WhitneyPatchTreeSoundness.trace active parent i :=
  rfl

theorem reaction_eq (ρ : WhitneyPatchTreeSoundness.Reactions (F := F) active parent)
    (i : Fin (n + 1)) :
    reaction active parent Fin.succ ρ i = WhitneyPatchTreeSoundness.reaction active parent ρ i :=
  rfl

/-- An admitted rooted tree is a glued seam graph. -/
theorem glued (admitted : Admitted active parent) : Glued parent Fin.succ active :=
  (WhitneyPatchGraphTopology.Tree.admitted_glued admitted).2

variable {W : Type*} [AddCommGroup W] [Module F W]
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)]
  {A : (i : Fin (n + 1)) → BilinForm F (Local active F i)}
  {work : (i : Fin (n + 1)) → Local active F i →ₗ[F] W}
  {P : (i : Fin (n + 1)) → Local active F i →ₗ[F] S i}
  {c : ∀ i, Chart (A i) (WhitneyPatchTreeSoundness.trace active parent i) (work i) (P i)}
  {ρ : WhitneyPatchTreeSoundness.Reactions (F := F) active parent}
  {z : (i : Fin (n + 1)) → S i} {y : W →ₗ[F] F}

/-- A tree adjoint certificate is a balanced seam-graph certificate. Its `rooted` and
`matched` fields are not used. -/
theorem balanced (h : WhitneyPatchTreeSoundness.ReducedAdjoint active parent c ρ z y) :
    Balanced active parent Fin.succ c ρ z y := ⟨h.station⟩

/-- `ReducedAdjoint.excludes` is the tree instance of `Balanced.excludes`. -/
theorem excludes [LinearOrder F] [IsStrictOrderedRing F]
    (h : WhitneyPatchTreeSoundness.ReducedAdjoint active parent c ρ z y)
    (psd : ∀ i, (A i).IsPosSemidef) (b : W) (budget : F)
    (strict : budget * WhitneyPatchTreeSoundness.reducedEnergy active parent c z < (y b)^2) :
    ¬ ∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget :=
  (balanced active parent h).excludes active parent Fin.succ psd b budget strict

/-- The tree primal theorem is the seam-graph one on the tree's pairs. -/
theorem global_primal_iff [LinearOrder F] [IsStrictOrderedRing F]
    (admitted : Admitted active parent)
    (psd : ∀ i, (A i).IsPosSemidef) (b : W) (budget : F) :
    (∃ g : E → F, let x := restrict active g
      chainWork active work x = b ∧ chainForm active A x x ≤ budget) ↔
    ∃ s, WhitneyPatchTreeSoundness.Matched active parent
        (WhitneyPatchTreeSoundness.lifted active parent c s) ∧
      chainWork active work (WhitneyPatchTreeSoundness.lifted active parent c s) = b ∧
      WhitneyPatchTreeSoundness.reducedEnergy active parent c s ≤ budget :=
  WhitneyPatchGraphSoundness.global_primal_iff active parent Fin.succ c
    (glued active parent admitted) psd b budget

end Tree

namespace Physical

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchMeshAssembly WhitneyPatchPhysicalSoundness
open WhitneyPatchChainSoundness.Physical (active curl work)

noncomputable section

variable {n : ℕ} {C E W σ : Type*} [Fintype C] [Fintype E] {cells : C → Tet}
  (frame : Frame cells E) (tests : W → E → ℝ) (owner : C → Fin (n + 1))
  (left right : σ → Fin (n + 1)) (h : ℝ)
  {S : Fin (n + 1) → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module ℝ (S i)]

abbrev PatchChart (P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i) (i : Fin (n + 1)) :=
  Chart (curl frame owner h i) (trace (active frame owner) left right i)
    (work frame tests owner h i) (P i)

variable {P : ∀ i, Local (active frame owner) ℝ i →ₗ[ℝ] S i}
  (c : ∀ i, PatchChart frame tests owner left right h P i)

def ReducedFeasible (b : W → ℝ) (budget : ℝ) : Prop :=
  ∃ s, Matched (active frame owner) left right (lifted (active frame owner) left right c s) ∧
    chainWork (active frame owner) (work frame tests owner h)
      (lifted (active frame owner) left right c s) = b ∧
    reducedEnergy (active frame owner) left right c s ≤ budget

/-- On a glued seam graph, trace-compatible reduced charts are equivalent to physical weak-curl
feasibility in the registered target span, for every signed work vector and every budget. -/
theorem budget_iff (mesh : CertifiedMesh frame h)
    (glued : Glued left right (active frame owner)) (b : W → ℝ) (budget : ℝ) :
    Feasible frame tests h b budget ↔
      ReducedFeasible frame tests owner left right h c b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [WhitneyPatchChainSoundness.Physical.partition_work,
    WhitneyPatchChainSoundness.Physical.partition_curl, ReducedFeasible] using
    global_primal_iff (active frame owner) left right c glued
      (fun i => localCurl_isPosSemidef frame _ h mesh.facets.positive) b budget

variable [Fintype σ] {c} {ρ : Reactions (F := ℝ) (active frame owner) left right} {z : ∀ i, S i}
  {y : (W → ℝ) →ₗ[ℝ] ℝ} (adj : Balanced (active frame owner) left right c ρ z y)

include adj in
/-- Strict exclusion for the physical target field and its distributional curl, from balance
alone. Ownership is a function of the cell, so patch energies and works partition the global
ones. -/
theorem excludes (mesh : CertifiedMesh frame h) (b : W → ℝ) (budget : ℝ)
    (strict : budget * reducedEnergy (active frame owner) left right c z < (y b)^2) :
    ¬ Feasible frame tests h b budget := by
  rw [feasible_iff_assembled frame tests h mesh]
  simpa only [WhitneyPatchChainSoundness.Physical.partition_work,
    WhitneyPatchChainSoundness.Physical.partition_curl] using
    adj.excludes (active frame owner) left right
      (fun i => localCurl_isPosSemidef frame _ h mesh.facets.positive) b budget strict

end
end Physical
end Max.WhitneyPatchGraphSoundness

/-- info: 'Max.WhitneyPatchGraphSoundness.range_restrict_eq_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.range_restrict_eq_ker

/-- info: 'Max.WhitneyPatchGraphSoundness.exists_matched_not_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.exists_matched_not_restrict

/-- info: 'Max.WhitneyPatchGraphSoundness.range_restrict_eq_ker_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.range_restrict_eq_ker_iff

/-- info: 'Max.WhitneyPatchGraphSoundness.matched_iff_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.matched_iff_restrict_iff

/-- info: 'Max.WhitneyPatchGraphSoundness.global_primal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.global_primal_iff

/-- info: 'Max.WhitneyPatchGraphSoundness.reaction_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.reaction_sum

/-- info: 'Max.WhitneyPatchGraphSoundness.reactions_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.reactions_telescope

/-- info: 'Max.WhitneyPatchGraphSoundness.Rows.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Rows.excludes

/-- info: 'Max.WhitneyPatchGraphSoundness.CrossedRow.false_infeasibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.CrossedRow.false_infeasibility

/-- info: 'Max.WhitneyPatchGraphSoundness.DoubleOwnership.false_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.DoubleOwnership.false_exclusion

/-- info: 'Max.WhitneyPatchGraphSoundness.Balanced.ofBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Balanced.ofBasis

/-- info: 'Max.WhitneyPatchGraphSoundness.Balanced.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Balanced.balance

/-- info: 'Max.WhitneyPatchGraphSoundness.Balanced.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Balanced.excludes

/-- info: 'Max.WhitneyPatchGraphSoundness.Balanced.least_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Balanced.least_energy

/-- info: 'Max.WhitneyPatchGraphSoundness.Tree.reaction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Tree.reaction_eq

/-- info: 'Max.WhitneyPatchGraphSoundness.Tree.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Tree.balanced

/-- info: 'Max.WhitneyPatchGraphSoundness.Tree.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Tree.excludes

/-- info: 'Max.WhitneyPatchGraphSoundness.Tree.global_primal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Tree.global_primal_iff

/-- info: 'Max.WhitneyPatchGraphSoundness.Physical.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Physical.budget_iff

/-- info: 'Max.WhitneyPatchGraphSoundness.Physical.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphSoundness.Physical.excludes
