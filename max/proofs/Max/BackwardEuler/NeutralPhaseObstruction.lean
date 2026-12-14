import Max.Remeshing.RemeshingPhaseCertificate
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # A neutral-mode obstruction to finite causal quadratic certificates

A shared stationary state tests equality in every outgoing edge slack at a
vertex minimizing its phase energy. The corresponding metric covector must
then annihilate every outgoing kernel. On arbitrary graphs, a uniformly bounded
decomposition of the stationary state into two deletable directions yields a
finite horizon for finding an edge that violates a proposed quadratic comparison.

Two coordinate-copy projections give an abstract switching example with sharp
squared gain two. Their full word language admits a maximum of two quadratic
forms, and announcing the next operation admits a single quadratic per phase.
-/

namespace Max.NeutralPhaseObstruction

set_option autoImplicit false

open LinearMap (BilinForm)
open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (Certificate propagate)

/-- A null vector of a symmetric nonnegative form pairs to zero with every vector. -/
theorem pairing_of_null {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : BilinForm ℝ E) (symm : B.IsSymm) (nonneg : ∀ x, 0 ≤ B x x)
    (q : E) (null : B q q = 0) (z : E) : B q z = 0 := by
  have affine (t : ℝ) : 0 ≤ 2 * t * B q z + B z z := by
    have h := nonneg (t • q + z)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, symm.eq z q, null, mul_zero] at h
    linarith
  by_contra h
  let t := -(B z z + 1) / (2 * B q z)
  have ht : 2 * t * B q z = -(B z z + 1) := by
    dsimp [t]
    field_simp
  linarith [affine t]

section Typed

variable {V : Type*} {Edge : V → V → Type*} {X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
variable (F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w)
variable (q : (v : V) → X v) (P : (v : V) → BilinForm ℝ (X v))

/-- At a phase minimizing the energy of a stationary section, its covector
pulls back from each destination, on all source vectors. -/
theorem neutral_covector [Fintype V] [Nonempty V]
    (fixed : ∀ v w (e : Edge v w), F v w e (q v) = q w)
    (symm : ∀ v, (P v).IsSymm)
    (descent : ∀ v w (e : Edge v w) (z : X v), P w (F v w e z) (F v w e z) ≤ P v z z) :
    ∃ v, ∀ w (e : Edge v w) (z : X v), P v (q v) z = P w (q w) (F v w e z) := by
  obtain ⟨v, _, small⟩ :=
    Finset.univ.exists_min_image (fun v : V => P v (q v) (q v)) Finset.univ_nonempty
  refine ⟨v, fun w e z => ?_⟩
  let D : BilinForm ℝ (X v) := P v - (P w).compl₁₂ (F v w e) (F v w e)
  have hs : D.IsSymm := ⟨fun x y => by
    change P v x y - P w _ _ = P v y x - P w _ _
    rw [(symm v).eq x y, (symm w).eq (F v w e x) (F v w e y)]⟩
  have hn (x : X v) : 0 ≤ D x x := sub_nonneg.mpr (descent v w e x)
  have hz : D (q v) (q v) = 0 := by
    change P v (q v) (q v) - P w (F v w e (q v)) (F v w e (q v)) = 0
    rw [fixed]
    exact sub_eq_zero.mpr <| le_antisymm (small w (Finset.mem_univ w))
      (by simpa only [fixed] using descent v w e (q v))
  have h := sub_eq_zero.mp (pairing_of_null D hs hn (q v) hz z)
  change P v (q v) z = P w (F v w e (q v)) (F v w e z) at h
  rwa [fixed] at h

/-- Directions deleted by at least one legal next edge from this vertex. -/
def outgoingKernels (v : V) : Set (X v) :=
  {z | ∃ (w : V) (e : Edge v w), F v w e z = 0}

/-- A stationary section in the span of the outgoing kernels at every phase
excludes any family of descending symmetric forms positive on that section. -/
theorem kernels_obstruct_quadratics [Fintype V] [Nonempty V]
    (fixed : ∀ v w (e : Edge v w), F v w e (q v) = q w)
    (spans : ∀ v, q v ∈ Submodule.span ℝ (outgoingKernels F v))
    (symm : ∀ v, (P v).IsSymm) (positive : ∀ v, 0 < P v (q v) (q v)) :
    ¬ ∀ v w (e : Edge v w) (z : X v), P w (F v w e z) (F v w e z) ≤ P v z z := by
  intro descent
  obtain ⟨v, pair⟩ := neutral_covector F q P fixed symm descent
  have killed : Submodule.span ℝ (outgoingKernels F v) ≤ LinearMap.ker (P v (q v)) := by
    apply Submodule.span_le.mpr
    rintro z ⟨w, e, hz⟩
    exact LinearMap.mem_ker.mpr (by rw [pair w e, hz, map_zero])
  exact (positive v).ne' (LinearMap.mem_ker.mp (killed (spans v)))

/-- A stationary state decomposes into two individually deletable directions whose phase
energies are each at most `B`. The two directions may be deleted by different edges. -/
def BoundedKernelSplit (B : ℝ) (v : V) : Prop :=
  ∃ r s : X v, q v = r + s ∧ r ∈ outgoingKernels F v ∧ s ∈ outgoingKernels F v ∧
    P v r r ≤ B ∧ P v s s ≤ B

/-- Find an input mapping to the exact stationary section whose source energy is at least
`m²/(4B)` below the source stationary energy. The perturbation uses one outgoing kernel. -/
theorem kernel_probe {m B : ℝ} (hm : 0 < m) (hB : 0 < B)
    (fixed : ∀ v w (e : Edge v w), F v w e (q v) = q w)
    (symm : ∀ v, (P v).IsSymm)
    (v : V) (lower : m ≤ P v (q v) (q v))
    (parts : BoundedKernelSplit F q P B v) :
    ∃ (w : V) (e : Edge v w) (x : X v), F v w e x = q w ∧
      P v x x ≤ P v (q v) (q v) - m ^ 2 / (4 * B) := by
  obtain ⟨r, s, split, kr, ks, br, bs⟩ := parts
  have sum : P v (q v) (q v) = P v (q v) r + P v (q v) s :=
    (congrArg (P v (q v)) split).trans (map_add _ _ _)
  obtain ⟨z, kz, bz, pairing⟩ : ∃ z : X v, z ∈ outgoingKernels F v ∧
      P v z z ≤ B ∧ m / 2 ≤ P v (q v) z := by
    rcases le_total (P v (q v) r) (P v (q v) s) with h | h
    · exact ⟨s, ks, bs, by linarith⟩
    · exact ⟨r, kr, br, by linarith⟩
  obtain ⟨w, e, hz⟩ := kz
  let t := m / (2 * B)
  have ht : 0 ≤ t := (div_pos hm (by positivity)).le
  have scaled := mul_le_mul_of_nonneg_left pairing ht
  have square := mul_le_mul_of_nonneg_left bz (sq_nonneg t)
  have drop : t ^ 2 * B - 2 * t * (m / 2) = -(m ^ 2 / (4 * B)) := by
    dsimp [t]
    field_simp
    ring
  refine ⟨w, e, q v - t • z, by simp only [map_sub, map_smul, hz, smul_zero, sub_zero, fixed], ?_⟩
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, (symm v).eq z (q v)]
  nlinarith only [scaled, square, drop]

/-- If a tested edge descends on the probe, one next neutral state must cost at least
`m²/(4B)` less. This argument applies to any cardinality of memory. -/
theorem forced_drop {m B : ℝ} (hm : 0 < m) (hB : 0 < B)
    (fixed : ∀ v w (e : Edge v w), F v w e (q v) = q w)
    (symm : ∀ v, (P v).IsSymm)
    (descent : ∀ v w (e : Edge v w) (z : X v), P w (F v w e z) (F v w e z) ≤ P v z z)
    (v : V) (lower : m ≤ P v (q v) (q v))
    (parts : BoundedKernelSplit F q P B v) :
    ∃ (w : V) (_ : Edge v w), P w (q w) (q w) ≤ P v (q v) (q v) - m ^ 2 / (4 * B) := by
  obtain ⟨w, e, z, hz, bound⟩ := kernel_probe F q P hm hB fixed symm v lower parts
  exact ⟨w, e, (hz ▸ descent v w e z).trans bound⟩

/-- From any start a failed edge check must be reachable within the stated finite horizon.
Its failing vector is mapped exactly to the registered stationary state at the destination. -/
theorem bounded_violation {m B : ℝ} (hm : 0 < m) (hB : 0 < B)
    (fixed : ∀ v w (e : Edge v w), F v w e (q v) = q w)
    (symm : ∀ v, (P v).IsSymm)
    (lower : ∀ v, m ≤ P v (q v) (q v))
    (parts : ∀ v, BoundedKernelSplit F q P B v)
    (start : V) (k : ℕ) (horizon : P start (q start) (q start) - k * (m ^ 2 / (4 * B)) < m) :
    ∃ (v w : V) (p : Path Edge start v) (e : Edge v w) (z : X v), p.length < k ∧
      F v w e z = q w ∧ P v z z < P w (q w) (q w) := by
  by_contra missing
  let δ := m ^ 2 / (4 * B)
  have walk (j : ℕ) (hj : j ≤ k) : ∃ (v : V) (p : Path Edge start v), p.length = j ∧
      P v (q v) (q v) ≤ P start (q start) (q start) - j * δ := by
    induction j with
    | zero => exact ⟨start, .nil, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨v, p, len, budget⟩ := ih (by omega)
      obtain ⟨w, e, z, hz, probe⟩ := kernel_probe F q P hm hB fixed symm v (lower v) (parts v)
      have safe : P w (q w) (q w) ≤ P v z z :=
        le_of_not_gt fun h => missing ⟨v, w, p, e, z, by omega, hz, h⟩
      refine ⟨w, p.snoc e, by simp [Path.length, len], ?_⟩
      change P v z z ≤ P v (q v) (q v) - δ at probe
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨v, _, _, h⟩ := walk k le_rfl
  exact horizon.not_ge ((lower v).trans h)

/-- Arbitrarily large causal memory cannot support a uniformly coercive quadratic family
if every phase has a uniformly bounded two-direction decomposition of its stationary state
into outgoing kernels. Iterating the forced loss gives a finite contradiction. -/
theorem no_uniform_quadratics [Nonempty V] {m B : ℝ} (hm : 0 < m) (hB : 0 < B)
    (fixed : ∀ v w (e : Edge v w), F v w e (q v) = q w)
    (symm : ∀ v, (P v).IsSymm)
    (lower : ∀ v, m ≤ P v (q v) (q v))
    (parts : ∀ v, BoundedKernelSplit F q P B v) :
    ¬ ∀ v w (e : Edge v w) (z : X v), P w (F v w e z) (F v w e z) ≤ P v z z := by
  intro descent
  let δ := m ^ 2 / (4 * B)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨start⟩ := ‹Nonempty V›
  obtain ⟨k, hk⟩ := exists_nat_gt (P start (q start) (q start) / δ)
  have big := (div_lt_iff₀ hd).mp hk
  have limit : P start (q start) (q start) - (k : ℝ) * δ < m := by linarith
  obtain ⟨v, w, _, e, z, _, hz, violated⟩ :=
    bounded_violation F q P hm hB fixed symm lower parts start k limit
  exact violated.not_ge (hz ▸ descent v w e z)

end Typed

namespace Copy

abbrev Plane := ℝ × ℝ

/-- Copy the chosen coordinate into both components. The two maps have integer entries. -/
def read (b : Bool) : Plane →ₗ[ℝ] ℝ :=
  if b then LinearMap.snd ℝ ℝ ℝ else LinearMap.fst ℝ ℝ ℝ

def copy (b : Bool) : Plane →ₗ[ℝ] Plane := (read b).prod (read b)

@[simp] theorem copy_false (x : Plane) : copy false x = (x.1, x.1) := rfl
@[simp] theorem copy_true (x : Plane) : copy true x = (x.2, x.2) := rfl

def mass (x : Plane) : ℝ := x.1 ^ 2 + x.2 ^ 2
def envelope (x : Plane) : ℝ := max (x.1 ^ 2) (x.2 ^ 2)

theorem envelope_step (b : Bool) (x : Plane) : envelope (copy b x) ≤ envelope x := by
  cases b <;> simp [envelope]

variable {V : Type*} {Edge : V → V → Type*} {v w : V}

def action (label : ∀ v w, Edge v w → Bool) (v w : V) (e : Edge v w) :
    Plane →ₗ[ℝ] Plane := copy (label v w e)

/-- A single maximum of two quadratic forms certifies all words on the original graph,
with exact physical comparison constants one half and one. -/
theorem envelope_certificate (label : ∀ v w, Edge v w → Bool) :
    Certificate (action label) (fun _ => mass) (fun _ => envelope)
      (fun _ => 1 / 2) (fun _ => 1) where
  alpha_pos _ := by norm_num
  beta_pos _ := by norm_num
  lower _ x := by
    dsimp [mass, envelope]
    linarith [le_max_left (x.1 ^ 2) (x.2 ^ 2), le_max_right (x.1 ^ 2) (x.2 ^ 2)]
  upper _ x := by
    rw [one_mul]
    exact max_le (by dsimp [mass]; linarith [sq_nonneg x.2])
      (by dsimp [mass]; linarith [sq_nonneg x.1])
  edge_le e x := envelope_step _ x

/-- Every typed execution is bounded in the square of its physical Euclidean norm. -/
theorem all_words_gain (label : ∀ v w, Edge v w → Bool)
    (p : Path Edge v w) (x : Plane) : mass (propagate (action label) p x) ≤ 2 * mass x := by
  have h := (envelope_certificate label).physical_propagate_le p x
  norm_num at h
  exact h

/-- A single copy attains the all-word factor on a unit input. -/
theorem gain_attained : mass ((1, 0) : Plane) = 1 ∧ mass (copy false (1, 0)) = 2 := by
  norm_num [mass]

/-- A causal memory update offers each of the two choices, then records the choice made. -/
abbrev PastEdge (update : V → Bool → V) (v w : V) := {b : Bool // update v b = w}

def pastLabel (update : V → Bool → V) (v w : V) (e : PastEdge update v w) : Bool := e.1

/-- For any edge labelling, read the operations in their order of execution. -/
def word (label : ∀ v w, Edge v w → Bool) : {w : V} → Path Edge v w → List Bool
  | _, .nil => []
  | _, .snoc p e => word label p ++ [label _ _ e]
termination_by structural _ p => p

/-- The chronological product depends only on the recorded word, including across graph lifts. -/
theorem propagate_eq_word (label : ∀ v w, Edge v w → Bool) (p : Path Edge v w) (x : Plane) :
    propagate (action label) p x = (word label p).foldl (fun z b => copy b z) x := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    rw [RemeshingPhaseCertificate.propagate_snoc, word, List.foldl_append, ← ih]
    rfl

theorem past_covers (update : V → Bool → V) (start : V) (xs : List Bool) :
    ∃ (w : V) (p : Path (PastEdge update) start w), word (pastLabel update) p = xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨start, .nil, rfl⟩
  | append_singleton xs b ih =>
    obtain ⟨w, p, h⟩ := ih
    exact ⟨update w b, p.snoc ⟨b, rfl⟩, congrArg (fun ys => ys ++ [b]) h⟩

private def neutral : Plane := (1, 1)
private def axis₁ : Plane := (1, 0)
private def axis₂ : Plane := (0, 1)

private theorem neutral_split : neutral = axis₁ + axis₂ := by
  norm_num [neutral, axis₁, axis₂, Prod.ext_iff]

private theorem neutral_mass : mass neutral = 2 := by norm_num [mass, neutral]

private theorem fixed (b : Bool) : copy b neutral = neutral := by cases b <;> rfl

private theorem axis₁_killed (update : V → Bool → V) (v : V) :
    axis₁ ∈ outgoingKernels (action (pastLabel update)) v :=
  ⟨update v true, ⟨true, rfl⟩, rfl⟩

private theorem axis₂_killed (update : V → Bool → V) (v : V) :
    axis₂ ∈ outgoingKernels (action (pastLabel update)) v :=
  ⟨update v false, ⟨false, rfl⟩, rfl⟩

private theorem past_split (update : V → Bool → V) (P : V → BilinForm ℝ Plane)
    (v : V) {B : ℝ} (h₁ : P v axis₁ axis₁ ≤ B) (h₂ : P v axis₂ axis₂ ≤ B) :
    BoundedKernelSplit (action (pastLabel update)) (fun _ => neutral) P B v :=
  ⟨axis₁, axis₂, neutral_split, axis₁_killed update v, axis₂_killed update v, h₁, h₂⟩

/-- Even positivity on the shared diagonal alone is incompatible with a descending quadratic
family for any finite causal memory that keeps both next choices available. -/
theorem no_finite_past_quadratics [Fintype V] [Nonempty V] (update : V → Bool → V)
    (P : V → BilinForm ℝ Plane) (symm : ∀ v, (P v).IsSymm)
    (positive : ∀ v, 0 < P v (1, 1) (1, 1)) :
    ¬ ∀ v w (e : PastEdge update v w) (x : Plane),
      P w (copy e.1 x) (copy e.1 x) ≤ P v x x := by
  apply kernels_obstruct_quadratics (action (pastLabel update)) (fun _ => neutral) P
    (fun _ _ e => fixed e.1) _ symm positive
  intro v
  rw [neutral_split]
  exact Submodule.add_mem _ (Submodule.subset_span (axis₁_killed update v))
    (Submodule.subset_span (axis₂_killed update v))

/-- The same obstruction persists with any cardinality of causal memory if the physical
comparison constants are uniform across the memory states. -/
theorem no_uniform_past_certificate [Nonempty V] (update : V → Bool → V)
    (P : V → BilinForm ℝ Plane) (symm : ∀ v, (P v).IsSymm)
    (alpha beta : V → ℝ) {a b : ℝ} (ha : 0 < a)
    (lower : ∀ v, a ≤ alpha v) (upper : ∀ v, beta v ≤ b) :
    ¬ Certificate (action (pastLabel update)) (fun _ => mass) (fun v x => P v x x) alpha beta := by
  intro c
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hb := (c.beta_pos v₀).trans_le (upper v₀)
  apply no_uniform_quadratics (action (pastLabel update)) (fun _ => neutral) P
    (m := 2 * a) (B := b) (by positivity) hb (fun _ _ e => fixed e.1) symm _ _ (fun _ _ e x => c.edge_le e x)
  · intro v
    have h := c.lower v neutral
    norm_num [mass, neutral] at h ⊢
    linarith [lower v]
  · intro v
    apply past_split update P v
    · exact (by simpa [mass, axis₁] using c.upper v axis₁ : P v axis₁ axis₁ ≤ beta v).trans (upper v)
    · exact (by simpa [mass, axis₂] using c.upper v axis₂ : P v axis₂ axis₂ ≤ beta v).trans (upper v)

/-- From any causal start, a proposed uniformly comparable quadratic fails on a reachable
edge before any integer horizon `k` with `2b - k a²/b < 2a`. -/
theorem bounded_past_violation (update : V → Bool → V) (P : V → BilinForm ℝ Plane)
    (symm : ∀ v, (P v).IsSymm) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lower : ∀ v x, a * mass x ≤ P v x x) (upper : ∀ v x, P v x x ≤ b * mass x)
    (start : V) (k : ℕ) (horizon : 2 * b - (k : ℝ) * (a ^ 2 / b) < 2 * a) :
    ∃ (v w : V) (p : Path (PastEdge update) start v) (e : PastEdge update v w) (z : Plane),
      p.length < k ∧ copy e.1 z = (1, 1) ∧ P v z z < P w (1, 1) (1, 1) := by
  refine bounded_violation (action (pastLabel update)) (fun _ => neutral) P
    (m := 2 * a) (B := b) (by positivity) hb (fun _ _ e => fixed e.1) symm ?_ ?_ start k ?_
  · intro v
    simpa only [neutral_mass, mul_comm a 2] using lower v neutral
  · intro v
    apply past_split update P v
    · simpa [mass, axis₁] using upper v axis₁
    · simpa [mass, axis₂] using upper v axis₂
  · have hu : P start neutral neutral ≤ 2 * b := by
      simpa only [neutral_mass, mul_comm b 2] using upper start neutral
    have price : (2 * a) ^ 2 / (4 * b) = a ^ 2 / b := by field_simp; ring
    rw [price]
    linarith

/-- A node announces the operation before execution. The arrival may announce either successor. -/
abbrev AnnouncedEdge (_ _ : Bool) := Unit

def announcedLabel (v w : Bool) (_ : AnnouncedEdge v w) : Bool := v

/-- Every word, including the empty word, lifts with either requested terminal announcement. -/
theorem announced_covers (xs : List Bool) (terminal : Bool) :
    ∃ (v : Bool) (p : Path AnnouncedEdge v terminal), word announcedLabel p = xs := by
  induction xs using List.reverseRecOn generalizing terminal with
  | nil => exact ⟨terminal, .nil, rfl⟩
  | append_singleton xs b ih =>
    obtain ⟨v, p, h⟩ := ih b
    exact ⟨v, p.snoc (), congrArg (fun ys => ys ++ [b]) h⟩

/-- The announced coordinate and the difference of the two coordinates give a sum of squares. -/
def announcedForm (b : Bool) : BilinForm ℝ Plane :=
  let diff := read false - read true
  (LinearMap.mul ℝ ℝ).compl₁₂ (read b) (read b) + (LinearMap.mul ℝ ℝ).compl₁₂ diff diff

theorem announcedForm_apply (b : Bool) (x y : Plane) :
    announcedForm b x y = read b x * read b y + (x.1 - x.2) * (y.1 - y.2) := rfl

theorem announcedForm_symm (b : Bool) : (announcedForm b).IsSymm := by
  constructor
  intro x y
  simp only [announcedForm_apply]
  ring

/-- A single registered announcement suffices for a coercive quadratic neutral-phase certificate. -/
theorem announced_certificate :
    Certificate (action announcedLabel) (fun _ => mass) (fun b x => announcedForm b x x)
      (fun _ => 1 / 3) (fun _ => 3) where
  alpha_pos _ := by norm_num
  beta_pos _ := by norm_num
  lower b x := by
    cases b
    · change (1 / 3 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) ≤ x.1 * x.1 + (x.1 - x.2) * (x.1 - x.2)
      nlinarith only [sq_nonneg (2 * x.1 - x.2), sq_nonneg (x.1 - x.2)]
    · change (1 / 3 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) ≤ x.2 * x.2 + (x.1 - x.2) * (x.1 - x.2)
      nlinarith only [sq_nonneg (2 * x.2 - x.1), sq_nonneg (x.1 - x.2)]
  upper b x := by
    cases b
    · change x.1 * x.1 + (x.1 - x.2) * (x.1 - x.2) ≤ 3 * (x.1 ^ 2 + x.2 ^ 2)
      nlinarith only [sq_nonneg (x.1 + x.2), sq_nonneg x.2]
    · change x.2 * x.2 + (x.1 - x.2) * (x.1 - x.2) ≤ 3 * (x.1 ^ 2 + x.2 ^ 2)
      nlinarith only [sq_nonneg (x.1 + x.2), sq_nonneg x.1]
  edge_le {v w} _ x := by
    have square := sq_nonneg (x.1 - x.2)
    cases v <;> cases w <;> simp [action, announcedLabel, announcedForm_apply, read] <;> nlinarith

end Copy

end Max.NeutralPhaseObstruction

/-- info: 'Max.NeutralPhaseObstruction.neutral_covector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.neutral_covector

/-- info: 'Max.NeutralPhaseObstruction.kernels_obstruct_quadratics' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.kernels_obstruct_quadratics

/-- info: 'Max.NeutralPhaseObstruction.bounded_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.bounded_violation

/-- info: 'Max.NeutralPhaseObstruction.no_uniform_quadratics' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.no_uniform_quadratics

/-- info: 'Max.NeutralPhaseObstruction.Copy.envelope_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.envelope_certificate

/-- info: 'Max.NeutralPhaseObstruction.Copy.all_words_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.all_words_gain

/-- info: 'Max.NeutralPhaseObstruction.Copy.gain_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.gain_attained

/-- info: 'Max.NeutralPhaseObstruction.Copy.propagate_eq_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.propagate_eq_word

/-- info: 'Max.NeutralPhaseObstruction.Copy.past_covers' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.past_covers

/-- info: 'Max.NeutralPhaseObstruction.Copy.no_finite_past_quadratics' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.no_finite_past_quadratics

/-- info: 'Max.NeutralPhaseObstruction.Copy.no_uniform_past_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.no_uniform_past_certificate

/-- info: 'Max.NeutralPhaseObstruction.Copy.bounded_past_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.bounded_past_violation

/-- info: 'Max.NeutralPhaseObstruction.Copy.announced_covers' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.announced_covers

/-- info: 'Max.NeutralPhaseObstruction.Copy.announced_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralPhaseObstruction.Copy.announced_certificate
