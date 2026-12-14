import Max.Remeshing.RemeshingProjectionGramOrder
import Max.Remeshing.RemeshingProjectionOrderControls

/-! # Controls for order certificates from Gram data

The fixtures live in the three-dimensional `Space` of `RemeshingProjectionOrderControls`, with
the parameter set `{0, 1, 2}` unless stated otherwise. The line fixture projects onto the lines
through `axis 0`, `slope (3/5) (4/5)` and `axis 1`. With the field `![1]` it satisfies every
hypothesis of `closed_read_le_of_gram` for the closed word `[lines 1, lines 2, lines 0]`, the
read `axis 0` and the input `axis 0`, where the bound is attained. The plane fixture uses the
frames `chain a b` and the word `word a b` of `RemeshingProjectionOrderControls`. Each control
keeps every hypothesis of `closed_read_le_of_gram` but one, or of `closed_read_le_of_order` for
`periodic_needed`, and the bound fails for that fixture. `varying_weight_fails` shows that
`Rise` fails for one parameter-dependent combination of two fields that satisfy it.
-/

namespace Max.RemeshingProjectionGramOrderControls

open RemeshingProjectionCycle RemeshingProjectionOrder RemeshingProjectionGramOrder
  RemeshingProjectionOrderControls Matrix
open scoped InnerProductSpace

set_option autoImplicit false

section Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram function `G s t i j = ⟪b s i, b t j⟫_ℝ`. -/
noncomputable def gramOf (b : ℝ → ι → Space) : ℝ → ℝ → Matrix ι ι ℝ :=
  fun s t => Matrix.of fun i j => ⟪b s i, b t j⟫_ℝ

/-- The frames given by the standard coefficient vectors. -/
def unitFrames : ℝ → ι → ι → ℝ := fun _ i => Pi.single i 1

@[simp] theorem unitFrames_dot (s : ℝ) (i : ι) (v : ι → ℝ) : unitFrames s i ⬝ᵥ v = v i := by
  simp [unitFrames]

/-- The hypotheses of `closed_read_le_of_gram` other than those on the word, the read and the
input. -/
def Certificate (S : Set ℝ) (P : ℝ → Projection Space) (b : ℝ → ι → Space)
    (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ) : Prop :=
  Realizes S b G ∧ OrthogonalFrames S G F ∧ PositiveFrames S G F ∧ Fixes S P b ∧ Into S P b ∧
    CrossNonneg S G F ∧ Rise S G F k ∧ Fall S G F k

/-- `byIndex u v w m` is `v` for `m = 1`, `w` for `m = 2`, and `u` otherwise. -/
def byIndex {α : Type*} (u v w : α) : ℕ → α
  | 1 => v
  | 2 => w
  | _ => u

/-- `idx t₁ t₂ s` is `1` for `s = t₁`, otherwise `2` for `s = t₂`, and `0` elsewhere. For
`t₁ = t₂` the value at that parameter is `1`. -/
noncomputable def idx (t₁ t₂ s : ℝ) : ℕ := if s = t₁ then 1 else if s = t₂ then 2 else 0

/-- The path `0, t₁, t₂, 0, 0, …`. -/
noncomputable def loop (t₁ t₂ : ℝ) (n : ℕ) : ℝ := if n = 1 then t₁ else if n = 2 then t₂ else 0

theorem idx_forward : idx 1 2 0 = 0 ∧ idx 1 2 1 = 1 ∧ idx 1 2 2 = 2 := by
  norm_num [idx]

theorem idx_reverse : idx (-1) (-2) 0 = 0 ∧ idx (-1) (-2) (-1) = 1 ∧ idx (-1) (-2) (-2) = 2 := by
  norm_num [idx]

theorem apply2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem unitFrames_entry (M : Matrix ι ι ℝ) (s t : ℝ) (i j : ι) :
    unitFrames s i ⬝ᵥ (M *ᵥ unitFrames t j) = M i j := by
  simp [unitFrames]

theorem dot2 (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem three_pairs {R : ℝ → ℝ → Prop} {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (rxy : R x y) (rxz : R x z) (ryz : R y z) :
    ∀ s ∈ ({x, y, z} : Set ℝ), ∀ t ∈ ({x, y, z} : Set ℝ), s < t → R s t := by
  intro s hs t ht hst
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    first | assumption | (exfalso; linarith)

theorem norm_sq_combo (c₀ c₁ : ℝ) : ‖c₀ • axis 0 + c₁ • axis 1‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_axis, norm_axis, real_inner_smul_left,
    real_inner_smul_right, axis_inner]
  simp [sq_abs]

theorem fails_of {r K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : K ^ 2 * L < r ^ 2) :
    ¬ |r| ≤ K * Real.sqrt L := by
  rw [not_le, ← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg K), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg K) hL) h

omit [DecidableEq ι] in
theorem frameProjection_congr {ψ ψ' : ι → Space} (h : ψ = ψ') (o : Orthonormal ℝ ψ)
    (o' : Orthonormal ℝ ψ') : frameProjection ψ o = frameProjection ψ' o' := by
  subst h
  rfl

end Common

section Lines

private theorem unit35 : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num

/-- The unit vector `slope (3/5) (4/5)` at the index `1`, `axis 1` at the index `2`, and `axis 0`
at every other index. -/
noncomputable def ray : ℕ → Space := byIndex (axis 0) (slope (3 / 5) (4 / 5)) (axis 1)

theorem norm_ray (m : ℕ) : ‖ray m‖ = 1 := by
  rcases m with _ | _ | _ | m <;> simp [ray, byIndex, norm_slope unit35]

/-- The one-member frames `![ray (idx 1 2 t)]`. -/
noncomputable def rays (t : ℝ) : Fin 1 → Space := ![ray (idx 1 2 t)]

/-- The projector onto the line through `ray (idx 1 2 t)`. -/
noncomputable def lines (t : ℝ) : Projection Space :=
  frameProjection (rays t) (orthonormal_single (norm_ray _))

theorem lines_apply (t : ℝ) (y : Space) :
    lines t y = ⟪ray (idx 1 2 t), y⟫_ℝ • ray (idx 1 2 t) := by
  simp [lines, rays, frameProjection_apply]

theorem ray_inner : ⟪ray 0, ray 1⟫_ℝ = 3 / 5 ∧ ⟪ray 0, ray 2⟫_ℝ = 0 ∧ ⟪ray 1, ray 2⟫_ℝ = 4 / 5 ∧
    ⟪ray 1, ray 0⟫_ℝ = 3 / 5 ∧ ⟪ray 2, ray 1⟫_ℝ = 4 / 5 ∧ ⟪ray 2, ray 0⟫_ℝ = 0 := by
  obtain ⟨s0, s1, -, t0, t1, -, -⟩ := slope_values (3 / 5) (4 / 5) 0 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ray, byIndex, axis_inner, s0, s1, t0, t1]

/-- With the constant field `![1]`, the line fixture on `{0, 1, 2}` satisfies `Certificate`. -/
theorem lines_certificate :
    Certificate ({0, 1, 2} : Set ℝ) lines rays (gramOf rays) unitFrames (fun _ => ![1]) := by
  obtain ⟨i0, i1, i2⟩ := idx_forward
  obtain ⟨r01, r02, r12, -, -, -⟩ := ray_inner
  have below (s t : ℝ) : ⟪ray (idx 1 2 s), ray (idx 1 2 t)⟫_ℝ ≤ 1 := by
    have h := real_inner_le_norm (ray (idx 1 2 s)) (ray (idx 1 2 t))
    rwa [norm_ray, norm_ray, one_mul] at h
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun s _ i i' h => absurd (Subsingleton.elim i i') h,
    fun s _ i => ?_, fun t _ j => frameProjection_self _ _ j,
    fun s _ t _ j => frameProjection_mem _ _ _, ?_, fun s _ t _ _ i => ?_,
    fun s _ t _ _ i => ?_⟩
  · fin_cases i
    simp [gramOf, rays, unitFrames, norm_ray]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j <;> fin_cases i <;>
      fin_cases j <;> simp [gramOf, rays, unitFrames, i0, i1, i2, r01, r02, r12] <;>
      norm_num
  · fin_cases i
    simpa [gramOf, rays, mulVec, norm_ray] using below s t
  · fin_cases i
    simpa [gramOf, rays, mulVec, norm_ray] using below s t

private theorem lines_visits {t₁ t₂ : ℝ} (m₁ : t₁ ∈ ({0, 1, 2} : Set ℝ))
    (m₂ : t₂ ∈ ({0, 1, 2} : Set ℝ)) (w : List (Projection Space))
    (targets : ∀ n (hn : n < w.length), w[n] = lines (loop t₁ t₂ (n + 1))) :
    Visits ({0, 1, 2} : Set ℝ) lines (loop t₁ t₂) w := by
  intro n hn
  refine ⟨?_, targets n hn⟩
  simp only [loop]
  split_ifs
  · exact m₁
  · exact m₂
  · simp

private theorem axis0_read (j : Fin 1) :
    ⟪axis 0, rays 0 j⟫_ℝ = 1 * (gramOf rays 0 0 *ᵥ ![1]) j := by
  fin_cases j
  simp [rays, gramOf, mulVec, idx_forward.1, ray, byIndex]

private theorem axis0_mem : axis 0 ∈ Submodule.span ℝ (Set.range (rays 0)) :=
  Submodule.subset_span ⟨0, by simp [rays, idx_forward.1, ray, byIndex]⟩

private theorem lines_constant : ‖∑ j, (![1] : Fin 1 → ℝ) j • rays 0 j‖ = 1 := by
  simp [rays, idx_forward.1, ray, byIndex]

/-- The line fixture satisfies `Certificate` on `{0, 1, 2}` with the field `![1]`. The word
`[lines 1, lines 2, lines 0]` satisfies `Visits` for `loop 1 2` and ends at `0`, the read
`axis 0` has `⟪axis 0, rays 0 j⟫_ℝ = 1 * (gramOf rays 0 0 *ᵥ ![1]) j`, and `axis 0` lies in the
span of `rays 0`. For the input `axis 0` the absolute signed read equals `|1|` times the norm of
`∑ j, ![1] j • rays 0 j` times the root of twice the loss. -/
theorem lines_attained :
    let w := [lines 1, lines 2, lines 0]
    Certificate ({0, 1, 2} : Set ℝ) lines rays (gramOf rays) unitFrames (fun _ => ![1]) ∧
      Visits ({0, 1, 2} : Set ℝ) lines (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪axis 0, rays 0 j⟫_ℝ = 1 * (gramOf rays 0 0 *ᵥ ![1]) j) ∧
      axis 0 ∈ Submodule.span ℝ (Set.range (rays 0)) ∧
      |⟪axis 0, wordMap w (axis 0) - axis 0⟫_ℝ| =
        |1| * ‖∑ j, (![1] : Fin 1 → ℝ) j • rays 0 j‖ * Real.sqrt (2 * loss w (axis 0)) := by
  intro w
  obtain ⟨i0, i1, i2⟩ := idx_forward
  have image : wordMap w (axis 0) = 0 := by
    change lines 0 (lines 2 (lines 1 (axis 0))) = 0
    simp [lines_apply, i0, i1, i2, ray, byIndex, axis_inner]
  refine ⟨lines_certificate, lines_visits (by simp) (by simp) w (fun n hn => ?_),
    by simp [w, loop], axis0_read, axis0_mem, ?_⟩
  · change n < 3 at hn
    interval_cases n <;> simp [w, loop]
  · rw [word_loss, image, lines_constant]
    simp

/-- The line fixture satisfies `Certificate` on `{0, 1, 2}` with the field `![1]`, the word
`[lines 1, lines 2]` satisfies `Visits` for `loop 1 2` but ends at `loop 1 2 2`, which is not
`0`, the read `axis 0` satisfies the read condition with `c = 1`, and `axis 0` lies in the span
of `rays 0`. For the input `axis 0` the bound of `closed_read_le_of_gram` fails for this
fixture. -/
theorem open_word_fails :
    let w := [lines 1, lines 2]
    Certificate ({0, 1, 2} : Set ℝ) lines rays (gramOf rays) unitFrames (fun _ => ![1]) ∧
      Visits ({0, 1, 2} : Set ℝ) lines (loop 1 2) w ∧ loop 1 2 w.length ≠ 0 ∧
      (∀ j, ⟪axis 0, rays 0 j⟫_ℝ = 1 * (gramOf rays 0 0 *ᵥ ![1]) j) ∧
      axis 0 ∈ Submodule.span ℝ (Set.range (rays 0)) ∧
      ¬ |⟪axis 0, wordMap w (axis 0) - axis 0⟫_ℝ| ≤
        |1| * ‖∑ j, (![1] : Fin 1 → ℝ) j • rays 0 j‖ * Real.sqrt (2 * loss w (axis 0)) := by
  intro w
  obtain ⟨i0, i1, i2⟩ := idx_forward
  obtain ⟨-, s1, -, t0, -, -, -⟩ := slope_values (3 / 5) (4 / 5) 0 0
  have image : wordMap w (axis 0) = (12 / 25 : ℝ) • axis 1 := by
    change lines 2 (lines 1 (axis 0)) = _
    simp only [lines_apply, i1, i2, ray, byIndex, real_inner_smul_right, t0, s1]
    norm_num
  refine ⟨lines_certificate, lines_visits (by simp) (by simp) w (fun n hn => ?_),
    by norm_num [w, loop], axis0_read, axis0_mem, ?_⟩
  · change n < 2 at hn
    interval_cases n <;> simp [w, loop]
  · rw [word_loss, image, lines_constant, abs_one]
    refine fails_of (by norm_num) ?_ ?_ <;>
      simp only [norm_smul, norm_axis, inner_sub_right, real_inner_smul_right, axis_inner] <;>
      norm_num

/-- The line fixture satisfies `Certificate` on `{0, 1, 2}` with the field `![1]`, the word
`[lines 2, lines 1, lines 0]` satisfies `Visits` for `loop 2 1` and ends at `0`, and the read
`axis 0` satisfies the read condition with `c = 1`. The input `-axis 0 + (1/2) • axis 1` does not
lie in the span of `rays 0`, and the bound of `closed_read_le_of_gram` fails for this
fixture. -/
theorem input_needed :
    let w := [lines 2, lines 1, lines 0]
    let x := (-1 : ℝ) • axis 0 + (1 / 2 : ℝ) • axis 1
    Certificate ({0, 1, 2} : Set ℝ) lines rays (gramOf rays) unitFrames (fun _ => ![1]) ∧
      Visits ({0, 1, 2} : Set ℝ) lines (loop 2 1) w ∧ loop 2 1 w.length = 0 ∧
      (∀ j, ⟪axis 0, rays 0 j⟫_ℝ = 1 * (gramOf rays 0 0 *ᵥ ![1]) j) ∧
      x ∉ Submodule.span ℝ (Set.range (rays 0)) ∧
      ¬ |⟪axis 0, wordMap w x - x⟫_ℝ| ≤
        |1| * ‖∑ j, (![1] : Fin 1 → ℝ) j • rays 0 j‖ * Real.sqrt (2 * loss w x) := by
  intro w x
  obtain ⟨i0, i1, i2⟩ := idx_forward
  obtain ⟨s0, -, -, -, t1, -, -⟩ := slope_values (3 / 5) (4 / 5) 0 0
  have image : wordMap w x = (6 / 25 : ℝ) • axis 0 := by
    change lines 0 (lines 1 (lines 2 x)) = _
    simp only [lines_apply, i0, i1, i2, ray, byIndex, x, inner_add_right, real_inner_smul_right,
      s0, t1, axis_inner]
    norm_num
  refine ⟨lines_certificate, lines_visits (by simp) (by simp) w (fun n hn => ?_),
    by simp [w, loop], axis0_read, fun hx => ?_, ?_⟩
  · change n < 3 at hn
    interval_cases n <;> simp [w, loop]
  · obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    have h := congrArg (fun z => ⟪axis 1, z⟫_ℝ) hd
    simp [rays, i0, ray, byIndex, x, inner_add_right, real_inner_smul_right, axis_inner] at h
  · rw [word_loss, image, lines_constant, abs_one, norm_sq_combo]
    refine fails_of (by norm_num) ?_ ?_ <;>
      simp only [x, norm_smul, norm_axis, inner_sub_right, inner_add_right, real_inner_smul_right,
        axis_inner] <;>
      norm_num

end Lines

section Planes

/-- The frames `chain a b (idx t₁ t₂ s)`. -/
noncomputable def frames (t₁ t₂ a b s : ℝ) : Fin 2 → Space := chain a b (idx t₁ t₂ s)

/-- The projector onto the span of `frames t₁ t₂ a b t`. -/
noncomputable def planes (t₁ t₂ a b : ℝ) (unit : a ^ 2 + b ^ 2 = 1) (t : ℝ) :
    Projection Space :=
  frameProjection (frames t₁ t₂ a b t) (chain_orthonormal unit _)

/-- The Gram matrices `⟪chain a b m i, chain a b n j⟫_ℝ`. -/
noncomputable def chainGram (a b : ℝ) (m n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ⟪chain a b m i, chain a b n j⟫_ℝ

theorem chainGram_values {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    chainGram a b 0 1 = !![0, 0; 0, 1] ∧ chainGram a b 0 2 = !![a, 0; b, 0] ∧
      chainGram a b 1 2 = !![0, 1; b, 0] ∧ (∀ m, chainGram a b m m = 1) ∧
      ∀ m n, chainGram a b n m = (chainGram a b m n)ᵀ := by
  obtain ⟨s0, s1, s2, -, -, -, -⟩ := slope_values a b a b
  refine ⟨?_, ?_, ?_, fun m => ?_, fun m n => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chainGram, chain, axis_inner]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chainGram, chain, axis_inner, s0, s1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chainGram, chain, axis_inner, s1, s2]
  · ext i j
    simp only [chainGram, of_apply, orthonormal_iff_ite.mp (chain_orthonormal unit m) i j,
      one_apply]
  · ext i j
    simp [chainGram, real_inner_comm]

theorem forward_gram {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    gramOf (frames 1 2 a b) 0 1 = !![0, 0; 0, 1] ∧ gramOf (frames 1 2 a b) 0 2 = !![a, 0; b, 0] ∧
      gramOf (frames 1 2 a b) 1 2 = !![0, 1; b, 0] ∧ ∀ s, gramOf (frames 1 2 a b) s s = 1 := by
  obtain ⟨g01, g02, g12, diag, -⟩ := chainGram_values unit
  obtain ⟨i0, i1, i2⟩ := idx_forward
  refine ⟨?_, ?_, ?_, fun s => diag _⟩
  · change chainGram a b (idx 1 2 0) (idx 1 2 1) = _
    rw [i0, i1, g01]
  · change chainGram a b (idx 1 2 0) (idx 1 2 2) = _
    rw [i0, i2, g02]
  · change chainGram a b (idx 1 2 1) (idx 1 2 2) = _
    rw [i1, i2, g12]

theorem reverse_gram {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) :
    gramOf (frames (-1) (-2) a b) (-1) 0 = !![0, 0; 0, 1] ∧
      gramOf (frames (-1) (-2) a b) (-2) 0 = !![a, b; 0, 0] ∧
      gramOf (frames (-1) (-2) a b) (-2) (-1) = !![0, b; 1, 0] ∧
      ∀ s, gramOf (frames (-1) (-2) a b) s s = 1 := by
  obtain ⟨g01, g02, g12, diag, swap⟩ := chainGram_values unit
  obtain ⟨i0, i1, i2⟩ := idx_reverse
  refine ⟨?_, ?_, ?_, fun s => diag _⟩
  · change chainGram a b (idx (-1) (-2) (-1)) (idx (-1) (-2) 0) = _
    rw [i0, i1, swap, g01]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · change chainGram a b (idx (-1) (-2) (-2)) (idx (-1) (-2) 0) = _
    rw [i0, i2, swap, g02]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · change chainGram a b (idx (-1) (-2) (-2)) (idx (-1) (-2) (-1)) = _
    rw [i1, i2, swap, g12]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- For `a ^ 2 + b ^ 2 = 1`, the plane fixture with frames `frames t₁ t₂ a b` and the Gram
function `gramOf (frames t₁ t₂ a b)` satisfies `Realizes`, `OrthogonalFrames` and
`PositiveFrames` for `unitFrames`, `Fixes` and `Into`, on every parameter set. -/
theorem planes_common {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) (t₁ t₂ : ℝ) (S : Set ℝ) :
    Realizes S (frames t₁ t₂ a b) (gramOf (frames t₁ t₂ a b)) ∧
      OrthogonalFrames S (gramOf (frames t₁ t₂ a b)) unitFrames ∧
      PositiveFrames S (gramOf (frames t₁ t₂ a b)) unitFrames ∧
      Fixes S (planes t₁ t₂ a b unit) (frames t₁ t₂ a b) ∧
      Into S (planes t₁ t₂ a b unit) (frames t₁ t₂ a b) := by
  have diag (s : ℝ) : gramOf (frames t₁ t₂ a b) s s = 1 := (chainGram_values unit).2.2.2.1 _
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun s _ i i' h => ?_, fun s _ i => ?_,
    fun t _ j => frameProjection_self _ _ j, fun s _ t _ j => frameProjection_mem _ _ _⟩
  · rw [diag, one_mulVec, unitFrames_dot]
    simp [unitFrames, Ne.symm h]
  · rw [diag, one_mulVec, unitFrames_dot]
    simp [unitFrames]

theorem planes_targets {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) {t₁ t₂ : ℝ} (h₁ : t₁ ≠ 0)
    (h₂ : t₂ ≠ 0) (h₁₂ : t₂ ≠ t₁) (n : ℕ) (hn : n < (word a b unit).length) :
    (word a b unit)[n] = planes t₁ t₂ a b unit (loop t₁ t₂ (n + 1)) := by
  change n < 3 at hn
  interval_cases n
  · exact frameProjection_congr (by simp [loop, idx]) (chain_orthonormal unit 1)
      (chain_orthonormal unit _)
  · exact frameProjection_congr (by simp [loop, idx, h₁₂]) (chain_orthonormal unit 2)
      (chain_orthonormal unit _)
  · refine frameProjection_congr ?_ (chain_orthonormal unit 3) (chain_orthonormal unit _)
    change chain a b 0 = chain a b (idx t₁ t₂ (loop t₁ t₂ 3))
    rw [show idx t₁ t₂ (loop t₁ t₂ 3) = 0 by simp [loop, idx, Ne.symm h₁, Ne.symm h₂]]

theorem planes_visits {a b : ℝ} (unit : a ^ 2 + b ^ 2 = 1) {t₁ t₂ : ℝ} (h₁ : t₁ ≠ 0)
    (h₂ : t₂ ≠ 0) (h₁₂ : t₂ ≠ t₁) {S : Set ℝ} (m₁ : t₁ ∈ S) (m₂ : t₂ ∈ S) (m₀ : (0 : ℝ) ∈ S) :
    Visits S (planes t₁ t₂ a b unit) (loop t₁ t₂) (word a b unit) ∧
      loop t₁ t₂ (word a b unit).length = 0 := by
  refine ⟨fun n hn => ⟨?_, planes_targets unit h₁ h₂ h₁₂ n hn⟩, by simp [word, loop]⟩
  simp only [loop]
  split_ifs
  · exact m₁
  · exact m₂
  · exact m₀

private theorem neg_values :
    ⟪axis 0 + axis 1, wordMap (word (-3 / 5) (4 / 5) (by norm_num)) (axis 0 + axis 1) -
        (axis 0 + axis 1)⟫_ℝ = -46 / 25 ∧
      2 * loss (word (-3 / 5) (4 / 5) (by norm_num)) (axis 0 + axis 1) = 34 / 25 := by
  have frame : axis 0 + axis 1 = (1 : ℝ) • axis 0 + (1 : ℝ) • axis 1 := by simp
  obtain ⟨read, energy⟩ := word_coordinates (a := -3 / 5) (b := 4 / 5) (by norm_num)
    (axis 0 + axis 1) 1 1
  rw [← frame] at read energy
  refine ⟨read.trans ?_, energy.trans (by norm_num)⟩
  simp only [inner_add_left, axis_inner]
  norm_num

private theorem norm_sum_axes : ‖axis 0 + axis 1‖ ^ 2 = 2 := by
  have h := norm_sq_combo 1 1
  simp only [one_smul] at h
  rw [h]
  norm_num

/-- If `K = ‖axis 0 + axis 1‖`, the read and input `axis 0 + axis 1` of the word
`word (-3/5) (4/5)` violate the bound with constant `|1| * K`. -/
theorem neg_fails (K : ℝ) (hK : K = ‖axis 0 + axis 1‖) :
    ¬ |⟪axis 0 + axis 1, wordMap (word (-3 / 5) (4 / 5) (by norm_num)) (axis 0 + axis 1) -
        (axis 0 + axis 1)⟫_ℝ| ≤
      |1| * K * Real.sqrt (2 * loss (word (-3 / 5) (4 / 5) (by norm_num)) (axis 0 + axis 1)) := by
  obtain ⟨read, energy⟩ := neg_values
  rw [read, energy, abs_one, one_mul, hK]
  refine fails_of (norm_nonneg _) (by norm_num) ?_
  rw [norm_sum_axes]
  norm_num

/-- For the plane fixture with `a = -3/5`, `b = 4/5`, the read and input `axis 0 + axis 1`, and
`k 0 = (1, 1)`: on `{0, 1, 2}` the word `word a b` visits `loop 1 2` and ends at `0`, the read
has coefficients `1 * (gramOf b 0 0 *ᵥ k 0) j`, the input lies in the span of the first frame,
and the bound with constant `‖∑ j, k 0 j • b 0 j‖` fails for this fixture. -/
theorem neg_rest (k : ℝ → Fin 2 → ℝ) (k0 : k 0 = ![1, 1]) :
    Visits ({0, 1, 2} : Set ℝ) (planes 1 2 (-3 / 5) (4 / 5) (by norm_num)) (loop 1 2)
        (word (-3 / 5) (4 / 5) (by norm_num)) ∧
      loop 1 2 (word (-3 / 5) (4 / 5) (by norm_num)).length = 0 ∧
      (∀ j, ⟪axis 0 + axis 1, frames 1 2 (-3 / 5) (4 / 5) 0 j⟫_ℝ =
        1 * (gramOf (frames 1 2 (-3 / 5) (4 / 5)) 0 0 *ᵥ k 0) j) ∧
      axis 0 + axis 1 ∈ Submodule.span ℝ (Set.range (frames 1 2 (-3 / 5) (4 / 5) 0)) ∧
      ¬ |⟪axis 0 + axis 1, wordMap (word (-3 / 5) (4 / 5) (by norm_num)) (axis 0 + axis 1) -
          (axis 0 + axis 1)⟫_ℝ| ≤
        |1| * ‖∑ j, k 0 j • frames 1 2 (-3 / 5) (4 / 5) 0 j‖ *
          Real.sqrt (2 * loss (word (-3 / 5) (4 / 5) (by norm_num)) (axis 0 + axis 1)) := by
  have f0 : frames 1 2 (-3 / 5) (4 / 5) 0 = ![axis 0, axis 1] := by
    simp only [frames, idx_forward.1]
    rfl
  obtain ⟨visits, closed⟩ := planes_visits (a := -3 / 5) (b := 4 / 5) (by norm_num)
    one_ne_zero two_ne_zero (by norm_num) (S := {0, 1, 2}) (by simp) (by simp) (by simp)
  refine ⟨visits, closed, fun j => ?_, ?_, neg_fails _ ?_⟩
  · rw [(forward_gram (a := -3 / 5) (b := 4 / 5) (by norm_num)).2.2.2, one_mulVec, k0, f0]
    fin_cases j <;> simp [inner_add_left, axis_inner]
  · rw [f0]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨1, rfl⟩)
  · rw [k0, f0]
    simp [Fin.sum_univ_two]

/-- Plane fixture with `a = -3/5`, `b = 4/5`, `unitFrames`, and the constant field `(1, 1)`, on
`{0, 1, 2}`: every hypothesis of `closed_read_le_of_gram` holds except `CrossNonneg`, and for the
read and input `axis 0 + axis 1` the bound fails for this fixture. -/
theorem cross_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (-3 / 5) (4 / 5)
    let k : ℝ → Fin 2 → ℝ := fun _ => ![1, 1]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    Realizes S b (gramOf b) ∧ OrthogonalFrames S (gramOf b) unitFrames ∧
      PositiveFrames S (gramOf b) unitFrames ∧ Fixes S P b ∧ Into S P b ∧
      ¬ CrossNonneg S (gramOf b) unitFrames ∧ Rise S (gramOf b) unitFrames k ∧
      Fall S (gramOf b) unitFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P b k w g
  obtain ⟨g01, g02, g12, diag⟩ := forward_gram (a := -3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, orthogonal, positive, fixes, into⟩ :=
    planes_common (a := -3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨visits, closed, read, input, fails⟩ := neg_rest k rfl
  refine ⟨realizes, orthogonal, positive, fixes, into, fun h => ?_, ?_, ?_, visits, closed,
    read, input, fails⟩
  · have h02 := h 0 (by simp [S]) 2 (by simp [S]) (by norm_num) 0 0
    rw [g02] at h02
    simp [unitFrames, mulVec, dotProduct] at h02
    norm_num at h02
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      rw [unitFrames_dot, Pi.sub_apply, apply2, apply2, diag, one_fin_two]
    · rw [g01]
      fin_cases i <;> simp [k, transpose_apply]
    · rw [g02]
      fin_cases i <;> norm_num [k, transpose_apply]
    · rw [g12]
      fin_cases i <;> norm_num [k, transpose_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      rw [unitFrames_dot, Pi.sub_apply, apply2, apply2, diag, one_fin_two]
    · rw [g01]
      fin_cases i <;> simp [k]
    · rw [g02]
      fin_cases i <;> norm_num [k]
    · rw [g12]
      fin_cases i <;> norm_num [k]

/-- The frame `F₂` at the parameter `2` and `unitFrames 0` at every other parameter. -/
noncomputable def swapped (F₂ : Fin 2 → Fin 2 → ℝ) (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
  byIndex (unitFrames 0) (unitFrames 0) F₂ (idx 1 2 s)

/-- `swapped` with the frame `((0, 0), (0, 1))` at `2`. -/
noncomputable def zeroFrames : ℝ → Fin 2 → Fin 2 → ℝ := swapped ![![0, 0], ![0, 1]]

/-- `swapped` with the frame `((0, 1), (0, 1))` at `2`. -/
noncomputable def doubleFrames : ℝ → Fin 2 → Fin 2 → ℝ := swapped ![![0, 1], ![0, 1]]

theorem swapped_values (F₂ : Fin 2 → Fin 2 → ℝ) :
    swapped F₂ 0 = unitFrames 0 ∧ swapped F₂ 1 = unitFrames 0 ∧ swapped F₂ 2 = F₂ := by
  obtain ⟨i0, i1, i2⟩ := idx_forward
  exact ⟨by simp [swapped, i0, byIndex], by simp [swapped, i1, byIndex],
    by simp [swapped, i2, byIndex]⟩

/-- The plane fixture with `a = -3/5`, `b = 4/5`, the constant field `(1, 1)`, and the frames
`zeroFrames` on `{0, 1, 2}`: every hypothesis of `closed_read_le_of_gram` holds except
`PositiveFrames`, and for the read and input `axis 0 + axis 1` the bound fails for this
fixture. -/
theorem positive_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (-3 / 5) (4 / 5)
    let k : ℝ → Fin 2 → ℝ := fun _ => ![1, 1]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    Realizes S b (gramOf b) ∧ OrthogonalFrames S (gramOf b) zeroFrames ∧
      ¬ PositiveFrames S (gramOf b) zeroFrames ∧ Fixes S P b ∧ Into S P b ∧
      CrossNonneg S (gramOf b) zeroFrames ∧ Rise S (gramOf b) zeroFrames k ∧
      Fall S (gramOf b) zeroFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P b k w g
  obtain ⟨g01, g02, g12, diag⟩ := forward_gram (a := -3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, -, -, fixes, into⟩ :=
    planes_common (a := -3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨visits, closed, read, input, fails⟩ := neg_rest k rfl
  obtain ⟨F0, F1, F2⟩ := swapped_values ![![0, 0], ![0, 1]]
  rw [← zeroFrames] at F0 F1 F2
  refine ⟨realizes, fun s hs i i' h => ?_, fun h => ?_, fixes, into, ?_, ?_, ?_, visits, closed,
    read, input, fails⟩
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rw [diag, one_mulVec]
    rcases hs with rfl | rfl | rfl <;> [rw [F0]; rw [F1]; rw [F2]] <;>
      fin_cases i <;> fin_cases i' <;> simp_all [unitFrames]
  · have h2 := h 2 (by simp [S]) 0
    rw [diag, one_mulVec, F2] at h2
    simp at h2
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j
    · rw [F0, F1, g01]
      fin_cases i <;> fin_cases j <;> simp [unitFrames]
    · rw [F0, F2, g02]
      fin_cases i <;> fin_cases j <;> simp [unitFrames, mulVec, dotProduct]
    · rw [F1, F2, g12]
      fin_cases i <;> fin_cases j <;> simp [unitFrames, mulVec, dotProduct]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, F1, F2, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply, apply2] <;>
      fin_cases i <;> norm_num [k, transpose_apply, unitFrames, Pi.single_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, F0, F1, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply, apply2] <;>
      fin_cases i <;> norm_num [k, unitFrames, Pi.single_apply]

/-- The plane fixture with `a = -3/5`, `b = 4/5`, the constant field `(1, 1)`, and the frames
`doubleFrames` on `{0, 1, 2}`: every hypothesis of `closed_read_le_of_gram` holds except
`OrthogonalFrames`, and for the read and input `axis 0 + axis 1` the bound
fails for this fixture. -/
theorem orthogonal_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (-3 / 5) (4 / 5)
    let k : ℝ → Fin 2 → ℝ := fun _ => ![1, 1]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    Realizes S b (gramOf b) ∧ ¬ OrthogonalFrames S (gramOf b) doubleFrames ∧
      PositiveFrames S (gramOf b) doubleFrames ∧ Fixes S P b ∧ Into S P b ∧
      CrossNonneg S (gramOf b) doubleFrames ∧ Rise S (gramOf b) doubleFrames k ∧
      Fall S (gramOf b) doubleFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P b k w g
  obtain ⟨g01, g02, g12, diag⟩ := forward_gram (a := -3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, -, -, fixes, into⟩ :=
    planes_common (a := -3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨visits, closed, read, input, fails⟩ := neg_rest k rfl
  obtain ⟨F0, F1, F2⟩ := swapped_values ![![0, 1], ![0, 1]]
  rw [← doubleFrames] at F0 F1 F2
  refine ⟨realizes, fun h => ?_, fun s hs i => ?_, fixes, into, ?_, ?_, ?_, visits, closed,
    read, input, fails⟩
  · have h2 := h 2 (by simp [S]) 0 1 (by decide)
    rw [diag, one_mulVec, F2] at h2
    simp [dotProduct] at h2
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rw [diag, one_mulVec]
    rcases hs with rfl | rfl | rfl <;> [rw [F0]; rw [F1]; rw [F2]] <;>
      fin_cases i <;> simp [unitFrames, dotProduct]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j <;>
      simp only [b, F0, F1, F2, g01, g02, g12, dot2, apply2] <;>
      fin_cases i <;> fin_cases j <;> norm_num [unitFrames, Pi.single_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, F1, F2, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply, apply2] <;>
      fin_cases i <;> norm_num [k, transpose_apply, unitFrames, Pi.single_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, F0, F1, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply, apply2] <;>
      fin_cases i <;> norm_num [k, unitFrames, Pi.single_apply]

/-- The plane fixture with `a = -3/5`, `b = 4/5`, `unitFrames`, the constant field `(1, 1)`, and
the identity matrix `G s t = 1` in place of the Gram function, on `{0, 1, 2}`: every hypothesis
of `closed_read_le_of_gram` holds except `Realizes`, and for the read and input
`axis 0 + axis 1` the bound fails for this fixture. -/
theorem realizes_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (-3 / 5) (4 / 5)
    let G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
    let k : ℝ → Fin 2 → ℝ := fun _ => ![1, 1]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    ¬ Realizes S b G ∧ OrthogonalFrames S G unitFrames ∧ PositiveFrames S G unitFrames ∧
      Fixes S P b ∧ Into S P b ∧ CrossNonneg S G unitFrames ∧ Rise S G unitFrames k ∧
      Fall S G unitFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (G 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P b G k w g
  obtain ⟨g01, g02, g12, diag⟩ := forward_gram (a := -3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨-, -, -, fixes, into⟩ :=
    planes_common (a := -3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨visits, closed, read, input, fails⟩ := neg_rest k rfl
  refine ⟨fun h => ?_, fun s _ i i' h => ?_, fun s _ i => ?_, fixes, into,
    fun s _ t _ _ i j => ?_, fun s _ t _ _ i => ?_, fun s _ t _ _ i => ?_, visits, closed,
    fun j => ?_, input, fails⟩
  · have h02 := h 0 (by simp [S]) 2 (by simp [S]) (by norm_num) 0 0
    change gramOf (frames 1 2 (-3 / 5) (4 / 5)) 0 2 0 0 = _ at h02
    rw [g02] at h02
    norm_num [G] at h02
  · simp [G, unitFrames, one_apply, h]
  · simp [G, unitFrames]
  · by_cases hij : i = j <;> simp [G, unitFrames, hij]
  · simp [G, k]
  · simp [G, k]
  · rw [read j, diag]

end Planes

section Positive

/-- The field `(1, 1)` at the parameters `t₁` and `t₂`, and `(4, 1)` at every other
parameter. -/
noncomputable def forwardField (t₁ t₂ s : ℝ) : Fin 2 → ℝ :=
  byIndex ![4, 1] ![1, 1] ![1, 1] (idx t₁ t₂ s)

/-- The field `(1, 4/5)` at the parameter `1`, `(1, 1)` at `2`, and `(3/5, 4/5)` at every other
parameter. -/
noncomputable def weightField (s : ℝ) : Fin 2 → ℝ :=
  byIndex ![3 / 5, 4 / 5] ![1, 4 / 5] ![1, 1] (idx 1 2 s)

private theorem pos_frame0 (t₁ t₂ : ℝ) (h₁ : (0 : ℝ) ≠ t₁) (h₂ : (0 : ℝ) ≠ t₂) :
    frames t₁ t₂ (3 / 5) (4 / 5) 0 = ![axis 0, axis 1] := by
  simp only [frames, idx, h₁, h₂, if_false]
  rfl

private theorem combo_mem (t₁ t₂ : ℝ) (h₁ : (0 : ℝ) ≠ t₁) (h₂ : (0 : ℝ) ≠ t₂) (c₀ c₁ : ℝ) :
    c₀ • axis 0 + c₁ • axis 1 ∈
      Submodule.span ℝ (Set.range (frames t₁ t₂ (3 / 5) (4 / 5) 0)) := by
  rw [pos_frame0 t₁ t₂ h₁ h₂]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- For the plane fixture with `a = 3/5`, `b = 4/5`, the read `4 • axis 0 + 1 • axis 1` and the
input `1 • axis 0 + (-1) • axis 1`, the bound with constant
`|1| * ‖4 • axis 0 + 1 • axis 1‖` fails. -/
theorem forward_fails :
    ¬ |⟪(4 : ℝ) • axis 0 + (1 : ℝ) • axis 1,
        wordMap (word (3 / 5) (4 / 5) (by norm_num)) ((1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1) -
          ((1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1)⟫_ℝ| ≤
      |1| * ‖(4 : ℝ) • axis 0 + (1 : ℝ) • axis 1‖ *
        Real.sqrt (2 * loss (word (3 / 5) (4 / 5) (by norm_num))
          ((1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1)) := by
  obtain ⟨read, energy⟩ := word_coordinates (a := 3 / 5) (b := 4 / 5) (by norm_num)
    ((4 : ℝ) • axis 0 + (1 : ℝ) • axis 1) 1 (-1)
  rw [read, energy, abs_one, one_mul]
  refine fails_of (norm_nonneg _) (by norm_num) ?_
  rw [norm_sq_combo]
  simp only [inner_add_left, real_inner_smul_left, axis_inner]
  norm_num

/-- Plane fixture with `a = 3/5`, `b = 4/5`, `unitFrames`, and `forwardField 1 2` on
`{0, 1, 2}`: every hypothesis of `closed_read_le_of_gram` holds except `Rise`, and for the read
`4 • axis 0 + 1 • axis 1` and the input `1 • axis 0 + (-1) • axis 1` the bound fails for this
fixture. -/
theorem rise_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (3 / 5) (4 / 5)
    let k := forwardField 1 2
    let w := word (3 / 5) (4 / 5) (by norm_num)
    let g := (4 : ℝ) • axis 0 + (1 : ℝ) • axis 1
    let x := (1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1
    Realizes S b (gramOf b) ∧ OrthogonalFrames S (gramOf b) unitFrames ∧
      PositiveFrames S (gramOf b) unitFrames ∧ Fixes S P b ∧ Into S P b ∧
      CrossNonneg S (gramOf b) unitFrames ∧ ¬ Rise S (gramOf b) unitFrames k ∧
      Fall S (gramOf b) unitFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      x ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w x - x⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w x) := by
  intro S P b k w g x
  obtain ⟨i0, i1, i2⟩ := idx_forward
  have k0 : k 0 = ![4, 1] := by simp [k, forwardField, i0, byIndex]
  have k1 : k 1 = ![1, 1] := by simp [k, forwardField, i1, byIndex]
  have k2 : k 2 = ![1, 1] := by simp [k, forwardField, i2, byIndex]
  have f0 := pos_frame0 1 2 (by norm_num) (by norm_num)
  obtain ⟨g01, g02, g12, diag⟩ := forward_gram (a := 3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, orthogonal, positive, fixes, into⟩ :=
    planes_common (a := 3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨visits, closed⟩ := planes_visits (a := 3 / 5) (b := 4 / 5) (by norm_num)
    one_ne_zero two_ne_zero (by norm_num) (S := S) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨realizes, orthogonal, positive, fixes, into, ?_, fun h => ?_, ?_, visits, closed,
    fun j => ?_, combo_mem 1 2 (by norm_num) (by norm_num) 1 (-1), ?_⟩
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j <;>
      simp only [b, g01, g02, g12, dot2, apply2] <;>
      fin_cases i <;> fin_cases j <;> norm_num [unitFrames, Pi.single_apply]
  · have h02 := h 0 (by simp [S]) 2 (by simp [S]) (by norm_num) 0
    simp only [b, k0, k2, diag, one_fin_two, g02, dot2, Pi.sub_apply, apply2] at h02
    norm_num [unitFrames, Pi.single_apply, transpose_apply] at h02
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, k0, k1, k2, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply,
        apply2] <;>
      fin_cases i <;> norm_num [unitFrames, Pi.single_apply]
  · simp only [b]
    rw [diag, one_mulVec, k0, f0]
    fin_cases j <;> simp [g, inner_add_left, real_inner_smul_left, axis_inner]
  · simp only [b, w, g, x]
    rw [k0, f0]
    simpa [Fin.sum_univ_two] using forward_fails

/-- Plane fixture with `a = 3/5`, `b = 4/5`, `unitFrames`, and `weightField` on `{0, 1, 2}`:
`Certificate` holds, the word `word a b` visits `loop 1 2` and ends at `0`, and the input
`3 • axis 0 + (-4) • axis 1` lies in the span of the first frame. No real `c` gives
`⟪axis 0, b 0 j⟫_ℝ = c * (gramOf b 0 0 *ᵥ weightField 0) j` for every `j`, the read `axis 0` lies
in the span of `b 0`, and the bound with the norm of the orthogonal projection of `axis 0` onto
that span as constant fails for this fixture. -/
theorem read_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (3 / 5) (4 / 5)
    let w := word (3 / 5) (4 / 5) (by norm_num)
    let x := (3 : ℝ) • axis 0 + (-4 : ℝ) • axis 1
    Certificate S P b (gramOf b) unitFrames weightField ∧ Visits S P (loop 1 2) w ∧
      loop 1 2 w.length = 0 ∧
      (¬ ∃ c : ℝ, ∀ j, ⟪axis 0, b 0 j⟫_ℝ = c * (gramOf b 0 0 *ᵥ weightField 0) j) ∧
      x ∈ Submodule.span ℝ (Set.range (b 0)) ∧ axis 0 ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪axis 0, wordMap w x - x⟫_ℝ| ≤
        ‖(Submodule.span ℝ (Set.range (b 0))).starProjection (axis 0)‖ *
          Real.sqrt (2 * loss w x) := by
  intro S P b w x
  obtain ⟨i0, i1, i2⟩ := idx_forward
  have k0 : weightField 0 = ![3 / 5, 4 / 5] := by simp [weightField, i0, byIndex]
  have k1 : weightField 1 = ![1, 4 / 5] := by simp [weightField, i1, byIndex]
  have k2 : weightField 2 = ![1, 1] := by simp [weightField, i2, byIndex]
  have f0 := pos_frame0 1 2 (by norm_num) (by norm_num)
  obtain ⟨g01, g02, g12, diag⟩ := forward_gram (a := 3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, orthogonal, positive, fixes, into⟩ :=
    planes_common (a := 3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨visits, closed⟩ := planes_visits (a := 3 / 5) (b := 4 / 5) (by norm_num)
    one_ne_zero two_ne_zero (by norm_num) (S := S) (by simp [S]) (by simp [S]) (by simp [S])
  have axis0 : axis 0 ∈ Submodule.span ℝ (Set.range (b 0)) := by
    simpa using combo_mem 1 2 (by norm_num) (by norm_num) 1 0
  refine ⟨⟨realizes, orthogonal, positive, fixes, into, ?_, ?_, ?_⟩, visits, closed, ?_,
    combo_mem 1 2 (by norm_num) (by norm_num) 3 (-4), axis0, ?_⟩
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j <;>
      simp only [b, g01, g02, g12, dot2, apply2] <;>
      fin_cases i <;> fin_cases j <;> norm_num [unitFrames, Pi.single_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, k0, k1, k2, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply,
        apply2] <;>
      fin_cases i <;> norm_num [unitFrames, Pi.single_apply, transpose_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, k0, k1, k2, diag, one_fin_two, g01, g02, g12, dot2, Pi.sub_apply,
        apply2] <;>
      fin_cases i <;> norm_num [unitFrames, Pi.single_apply]
  · rintro ⟨c, hc⟩
    have e0 := hc 0
    have e1 := hc 1
    simp only [b] at e0 e1
    rw [diag, one_mulVec, k0, f0] at e0 e1
    simp [axis_inner] at e0 e1
    rw [e1] at e0
    norm_num at e0
  · rw [Submodule.starProjection_eq_self_iff.mpr axis0, norm_axis]
    obtain ⟨read, energy⟩ := word_coordinates (a := 3 / 5) (b := 4 / 5) (by norm_num)
      (axis 0) 3 (-4)
    rw [read, energy]
    refine fails_of zero_le_one (by norm_num) ?_
    simp only [axis_inner]
    norm_num

/-- Plane fixture with `a = 3/5`, `b = 4/5`, `unitFrames`, and `forwardField (-1) (-2)` on
`{-2, -1, 0}`, with the parameters `-1` and `-2` in place of `1` and `2`: every hypothesis of
`closed_read_le_of_gram` holds except `Fall`, and for the read `4 • axis 0 + 1 • axis 1` and the
input `1 • axis 0 + (-1) • axis 1` the bound fails for this fixture. -/
theorem fall_needed :
    let S : Set ℝ := {-2, -1, 0}
    let P := planes (-1) (-2) (3 / 5) (4 / 5) (by norm_num)
    let b := frames (-1) (-2) (3 / 5) (4 / 5)
    let k := forwardField (-1) (-2)
    let w := word (3 / 5) (4 / 5) (by norm_num)
    let g := (4 : ℝ) • axis 0 + (1 : ℝ) • axis 1
    let x := (1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1
    Realizes S b (gramOf b) ∧ OrthogonalFrames S (gramOf b) unitFrames ∧
      PositiveFrames S (gramOf b) unitFrames ∧ Fixes S P b ∧ Into S P b ∧
      CrossNonneg S (gramOf b) unitFrames ∧ Rise S (gramOf b) unitFrames k ∧
      ¬ Fall S (gramOf b) unitFrames k ∧ Visits S P (loop (-1) (-2)) w ∧
      loop (-1) (-2) w.length = 0 ∧ (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      x ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w x - x⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w x) := by
  intro S P b k w g x
  obtain ⟨i0, i1, i2⟩ := idx_reverse
  have k0 : k 0 = ![4, 1] := by simp [k, forwardField, i0, byIndex]
  have k1 : k (-1) = ![1, 1] := by simp [k, forwardField, i1, byIndex]
  have k2 : k (-2) = ![1, 1] := by simp [k, forwardField, i2, byIndex]
  have f0 := pos_frame0 (-1) (-2) (by norm_num) (by norm_num)
  obtain ⟨g10, g20, g21, diag⟩ := reverse_gram (a := 3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, orthogonal, positive, fixes, into⟩ :=
    planes_common (a := 3 / 5) (b := 4 / 5) (by norm_num) (-1) (-2) S
  obtain ⟨visits, closed⟩ := planes_visits (a := 3 / 5) (b := 4 / 5) (t₁ := -1) (t₂ := -2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (S := S) (by simp [S])
    (by simp [S]) (by simp [S])
  refine ⟨realizes, orthogonal, positive, fixes, into, ?_, ?_, fun h => ?_, visits, closed,
    fun j => ?_, combo_mem (-1) (-2) (by norm_num) (by norm_num) 1 (-1), ?_⟩
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j <;>
      simp only [b, g10, g20, g21, dot2, apply2] <;>
      fin_cases i <;> fin_cases j <;> norm_num [unitFrames, Pi.single_apply]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      simp only [b, k0, k1, k2, diag, one_fin_two, g10, g20, g21, dot2, Pi.sub_apply,
        apply2] <;>
      fin_cases i <;> norm_num [unitFrames, Pi.single_apply, transpose_apply]
  · have h20 := h (-2) (by simp [S]) 0 (by simp [S]) (by norm_num) 0
    simp only [b, k0, k2, diag, one_fin_two, g20, dot2, Pi.sub_apply, apply2] at h20
    norm_num [unitFrames, Pi.single_apply] at h20
  · simp only [b]
    rw [diag, one_mulVec, k0, f0]
    fin_cases j <;> simp [g, inner_add_left, real_inner_smul_left, axis_inner]
  · simp only [b, w, g, x]
    rw [k0, f0]
    simpa [Fin.sum_univ_two] using forward_fails

/-- The weights `(4, 1)`, `(1, 1)`, `(1, 1)` at the indices `0`, `1`, `2`, and `(3/5, 4/5)` from
index `3` on. -/
noncomputable def openWeight : ℕ → Fin 2 → ℝ
  | 0 => ![4, 1]
  | 1 => ![1, 1]
  | 2 => ![1, 1]
  | _ => ![3 / 5, 4 / 5]

/-- For `word (3/5) (4/5)`, the frames `chain (3/5) (4/5)`, the steps `steps (3/5) (4/5)` and the
weights `openWeight`: the first frame is orthonormal, the frame at the word length is the first,
step `k` sends `φ k j` to `∑ i, A k i j • φ (k + 1) i`, and for every `k` below the word length
the step has nonnegative entries and satisfies both stepwise inequalities. The read
`4 • axis 0 + 1 • axis 1` has inner product `openWeight 0 j` with member `j` of the first frame,
and the input `1 • axis 0 + (-1) • axis 1` lies in the span of the first frame. The weights at the
word length differ from `openWeight 0`, and the bound of `closed_read_le_of_order` fails for this
fixture. -/
theorem periodic_needed :
    let w := word (3 / 5) (4 / 5) (by norm_num)
    let φ := chain (3 / 5) (4 / 5)
    let A := steps (3 / 5) (4 / 5)
    let p := openWeight
    let g := (4 : ℝ) • axis 0 + (1 : ℝ) • axis 1
    let x := (1 : ℝ) • axis 0 + (-1 : ℝ) • axis 1
    Orthonormal ℝ (φ 0) ∧ φ w.length = φ 0 ∧
      (∀ k (hk : k < w.length) j, w[k] (φ k j) = ∑ i, A k i j • φ (k + 1) i) ∧
      (∀ k < w.length, ∀ i j, 0 ≤ A k i j) ∧ (∀ k < w.length, A k *ᵥ p k ≤ p (k + 1)) ∧
      (∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k) ∧ p w.length ≠ p 0 ∧
      (∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j) ∧ x ∈ Submodule.span ℝ (Set.range (φ 0)) ∧
      ¬ |⟪g, wordMap w x - x⟫_ℝ| ≤ ‖∑ j, p 0 j • φ 0 j‖ * Real.sqrt (2 * loss w x) := by
  intro w φ A p g x
  obtain ⟨-, orthonormal, closed, transport, -, -⟩ := word_frames (a := 3 / 5) (b := 4 / 5)
    (by norm_num)
  obtain ⟨h0, h1, h2⟩ := steps_values (3 / 5 : ℝ) (4 / 5)
  have length : w.length = 3 := rfl
  have f0 : φ 0 = ![axis 0, axis 1] := rfl
  refine ⟨orthonormal 0, closed, transport,
    (weight_certificate (a := 3 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num)).1, fun k hk i => ?_, fun k hk i => ?_, fun h => ?_, fun j => ?_,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)), ?_⟩
  · rw [length] at hk
    interval_cases k <;> fin_cases i <;>
      norm_num [A, p, openWeight, h0, h1, h2, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [length] at hk
    interval_cases k <;> fin_cases i <;>
      norm_num [A, p, openWeight, h0, h1, h2, mulVec, dotProduct, Fin.sum_univ_two,
        transpose_apply]
  · have e := congrFun h 0
    norm_num [p, openWeight, length] at e
  · rw [f0]
    fin_cases j <;> simp [g, p, openWeight, inner_add_left, real_inner_smul_left, axis_inner]
  · have sum : ∑ j, p 0 j • φ 0 j = (4 : ℝ) • axis 0 + (1 : ℝ) • axis 1 := by
      simp [p, openWeight, f0, Fin.sum_univ_two]
    have fails := forward_fails
    rw [abs_one, one_mul] at fails
    rw [sum]
    exact fails

end Positive

section Geometry

/-- Plane fixture with `a = -3/5`, `b = 4/5`, `unitFrames`, and the constant field `(1, 1)` on
the interval `[0, 1]`: `Certificate` holds, target `n` of `word a b` is the projector at
`loop 1 2 (n + 1)`, the word ends at `0`, and the read and input `axis 0 + axis 1` satisfy the
read and input hypotheses. The parameter `loop 1 2 2 = 2` is outside the interval, `Visits`
fails, and the bound fails for this fixture. -/
theorem path_needed :
    let S : Set ℝ := Set.Icc 0 1
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let b := frames 1 2 (-3 / 5) (4 / 5)
    let k : ℝ → Fin 2 → ℝ := fun _ => ![1, 1]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    Certificate S P b (gramOf b) unitFrames k ∧
      (∀ n (hn : n < w.length), w[n] = P (loop 1 2 (n + 1))) ∧ loop 1 2 2 ∉ S ∧
      ¬ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P b k w g
  obtain ⟨g01, -, -, diag, -⟩ := chainGram_values (a := -3 / 5) (b := 4 / 5) (by norm_num)
  obtain ⟨realizes, orthogonal, positive, fixes, into⟩ :=
    planes_common (a := -3 / 5) (b := 4 / 5) (by norm_num) 1 2 S
  obtain ⟨-, closed, read, input, fails⟩ := neg_rest k rfl
  have outside : loop 1 2 2 ∉ S := by norm_num [loop, S]
  have pair (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) :
      gramOf b s t = !![0, 0; 0, 1] ∨ gramOf b s t = !![1, 0; 0, 1] := by
    have s0 : idx 1 2 s = 0 := by
      simp only [S, Set.mem_Icc] at hs ht
      simp [idx, show s ≠ 1 by linarith, show s ≠ 2 by linarith]
    change chainGram (-3 / 5) (4 / 5) (idx 1 2 s) (idx 1 2 t) = _ ∨
      chainGram (-3 / 5) (4 / 5) (idx 1 2 s) (idx 1 2 t) = _
    rw [s0]
    by_cases t1 : t = 1
    · left
      rw [t1, idx_forward.2.1, g01]
    · right
      simp only [S, Set.mem_Icc] at ht
      rw [show idx 1 2 t = 0 by simp [idx, t1, show t ≠ 2 by linarith], diag, one_fin_two]
  have selfGram (t : ℝ) : gramOf b t t = 1 := diag _
  refine ⟨⟨realizes, orthogonal, positive, fixes, into, fun s hs t ht hst i j => ?_,
    fun s hs t ht hst i => ?_, fun s hs t ht hst i => ?_⟩,
    planes_targets (a := -3 / 5) (b := 4 / 5) (by norm_num) one_ne_zero two_ne_zero
      (by norm_num), outside, fun h => outside (h 1 (by simp [w, word])).1, closed, read, input,
    fails⟩
  · rcases pair s t hs ht hst with h | h <;> rw [unitFrames_entry, h] <;>
      fin_cases i <;> fin_cases j <;> norm_num
  · rw [selfGram, one_fin_two]
    rcases pair s t hs ht hst with h | h <;> rw [h] <;>
      simp only [unitFrames_dot, Pi.sub_apply, apply2] <;> fin_cases i <;>
      norm_num [k, transpose_apply]
  · rw [selfGram, one_fin_two]
    rcases pair s t hs ht hst with h | h <;> rw [h] <;>
      simp only [unitFrames_dot, Pi.sub_apply, apply2] <;> fin_cases i <;> norm_num [k]

private theorem span_axes : Submodule.span ℝ (Set.range axis) = ⊤ := by
  have h : (axis : Fin 3 → Space) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    ext i : 1
    simp [axis]
  rw [h]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq

/-- With the standard basis `axis` as the fields at every parameter of `{0, 1, 2}`, `unitFrames`,
the constant field `(1, 1, 0)`, and the projectors `planes 1 2 (-3/5) (4/5)`: every hypothesis
of `closed_read_le_of_gram` holds except `Fixes`, and for the read and input `axis 0 + axis 1`
the bound fails for this fixture. -/
theorem fixes_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let b : ℝ → Fin 3 → Space := fun _ => axis
    let k : ℝ → Fin 3 → ℝ := fun _ => ![1, 1, 0]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    Realizes S b (gramOf b) ∧ OrthogonalFrames S (gramOf b) unitFrames ∧
      PositiveFrames S (gramOf b) unitFrames ∧ ¬ Fixes S P b ∧ Into S P b ∧
      CrossNonneg S (gramOf b) unitFrames ∧ Rise S (gramOf b) unitFrames k ∧
      Fall S (gramOf b) unitFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, b 0 j⟫_ℝ = 1 * (gramOf b 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (b 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤ |1| * ‖∑ j, k 0 j • b 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P b k w g
  have one (s t : ℝ) : gramOf b s t = 1 := by
    ext i j
    simp [gramOf, b, axis_inner, one_apply]
  obtain ⟨visits, closed⟩ := planes_visits (a := -3 / 5) (b := 4 / 5) (by norm_num)
    one_ne_zero two_ne_zero (by norm_num) (S := S) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun s _ i i' h => ?_, fun s _ i => ?_, fun h => ?_,
    fun s _ t _ j => ?_, fun s _ t _ _ i j => ?_, fun s _ t _ _ i => ?_, fun s _ t _ _ i => ?_,
    visits, closed, fun j => ?_, ?_, ?_⟩
  · simp [one, unitFrames, h]
  · simp [one, unitFrames]
  · have h1 := h 1 (by simp [S]) 0
    have zero : P 1 (b 1 0) = 0 := by
      simp [P, b, planes, frames, idx_forward.2.1, frameProjection_apply, Fin.sum_univ_two,
        chain, axis_inner]
    rw [zero] at h1
    have n := congrArg norm h1
    simp [b] at n
  · have top : Submodule.span ℝ (Set.range (b t)) = ⊤ := span_axes
    rw [top]
    exact Submodule.mem_top
  · rw [unitFrames_entry, one, one_apply]
    split_ifs <;> norm_num
  · simp [one, k]
  · simp [one, k]
  · rw [one, one_mulVec]
    fin_cases j <;> simp [g, b, k, inner_add_left, axis_inner]
  · have top : Submodule.span ℝ (Set.range (b 0)) = ⊤ := span_axes
    rw [top]
    exact Submodule.mem_top
  · refine neg_fails _ ?_
    simp [b, k, Fin.sum_univ_three]

/-- The one-member frames with the field `axis 2` at the parameters `1` and `2`, and
`axis 0 + axis 1` at every other parameter. -/
noncomputable def tilted (t : ℝ) : Fin 1 → Space :=
  ![byIndex (axis 0 + axis 1) (axis 2) (axis 2) (idx 1 2 t)]

/-- With the frames `tilted` on `{0, 1, 2}`, `unitFrames`, the constant field `![1]`, and the
projectors `planes 1 2 (-3/5) (4/5)`: every hypothesis of `closed_read_le_of_gram` holds except
`Into`, and for the read and input `axis 0 + axis 1` the bound fails for this fixture. -/
theorem into_needed :
    let S : Set ℝ := {0, 1, 2}
    let P := planes 1 2 (-3 / 5) (4 / 5) (by norm_num)
    let k : ℝ → Fin 1 → ℝ := fun _ => ![1]
    let w := word (-3 / 5) (4 / 5) (by norm_num)
    let g := axis 0 + axis 1
    Realizes S tilted (gramOf tilted) ∧ OrthogonalFrames S (gramOf tilted) unitFrames ∧
      PositiveFrames S (gramOf tilted) unitFrames ∧ Fixes S P tilted ∧ ¬ Into S P tilted ∧
      CrossNonneg S (gramOf tilted) unitFrames ∧ Rise S (gramOf tilted) unitFrames k ∧
      Fall S (gramOf tilted) unitFrames k ∧ Visits S P (loop 1 2) w ∧ loop 1 2 w.length = 0 ∧
      (∀ j, ⟪g, tilted 0 j⟫_ℝ = 1 * (gramOf tilted 0 0 *ᵥ k 0) j) ∧
      g ∈ Submodule.span ℝ (Set.range (tilted 0)) ∧
      ¬ |⟪g, wordMap w g - g⟫_ℝ| ≤
        |1| * ‖∑ j, k 0 j • tilted 0 j‖ * Real.sqrt (2 * loss w g) := by
  intro S P k w g
  obtain ⟨i0, i1, i2⟩ := idx_forward
  have t0 : tilted 0 0 = axis 0 + axis 1 := by simp [tilted, i0, byIndex]
  have t1 : tilted 1 0 = axis 2 := by simp [tilted, i1, byIndex]
  have t2 : tilted 2 0 = axis 2 := by simp [tilted, i2, byIndex]
  have gram (s t : ℝ) : gramOf tilted s t 0 0 = ⟪tilted s 0, tilted t 0⟫_ℝ := rfl
  have entry (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) (i : Fin 1) :
      (M *ᵥ v) i = M 0 0 * v 0 := by
    fin_cases i
    simp [mulVec, dotProduct]
  have i00 : ⟪axis 0 + axis 1, axis 0 + axis 1⟫_ℝ = 2 := by
    simp only [inner_add_left, inner_add_right, axis_inner]
    norm_num
  have i02 : ⟪axis 0 + axis 1, axis 2⟫_ℝ = 0 := by
    simp [inner_add_left, axis_inner]
  have i22 : ⟪axis 2, axis 2⟫_ℝ = 1 := by simp
  have proj (t : ℕ) (y : Space) (ht : t = 0 ∨ t = 1 ∨ t = 2) :
      frameProjection (chain (-3 / 5) (4 / 5) t) (chain_orthonormal (by norm_num) t) y =
        ∑ i, ⟪chain (-3 / 5) (4 / 5) t i, y⟫_ℝ • chain (-3 / 5) (4 / 5) t i :=
    frameProjection_apply _ _ _
  obtain ⟨visits, closed⟩ := planes_visits (a := -3 / 5) (b := 4 / 5) (by norm_num)
    one_ne_zero two_ne_zero (by norm_num) (S := S) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun s _ i i' h => absurd (Subsingleton.elim i i') h,
    fun s hs i => ?_, fun t ht j => ?_, fun h => ?_, ?_, ?_, ?_, visits, closed, fun j => ?_,
    Submodule.subset_span ⟨0, t0⟩, neg_fails _ (by simp [k, t0])⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [unitFrames_entry, gram]
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · rw [t0, i00]
      norm_num
    · rw [t1, i22]
      norm_num
    · rw [t2, i22]
      norm_num
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · change frameProjection (chain _ _ (idx 1 2 0)) _ (tilted 0 0) = tilted 0 0
      rw [t0]
      simp only [i0]
      rw [map_add]
      exact congrArg₂ (· + ·) (frameProjection_self (chain (-3 / 5) (4 / 5) 0) _ 0)
        (frameProjection_self (chain (-3 / 5) (4 / 5) 0) _ 1)
    · change frameProjection (chain _ _ (idx 1 2 1)) _ (tilted 1 0) = tilted 1 0
      rw [t1]
      simp only [i1]
      exact frameProjection_self (chain (-3 / 5) (4 / 5) 1) _ 0
    · change frameProjection (chain _ _ (idx 1 2 2)) _ (tilted 2 0) = tilted 2 0
      rw [t2]
      simp only [i2]
      exact frameProjection_self (chain (-3 / 5) (4 / 5) 2) _ 1
  · have h01 := h 0 (by simp [S]) 1 (by simp [S]) 0
    change frameProjection (chain _ _ (idx 1 2 1)) _ (tilted 0 0) ∈ _ at h01
    rw [t0] at h01
    simp only [i1] at h01
    rw [frameProjection_apply, Fin.sum_univ_two] at h01
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h01
    have c := congrArg (fun z => ⟪axis 1, z⟫_ℝ) hd
    simp [t1, chain, inner_add_right, real_inner_smul_right, axis_inner] at c
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i j <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : j = 0 := Subsingleton.elim _ _ <;> rw [unitFrames_entry, gram]
    · rw [t0, t1, i02]
    · rw [t0, t2, i02]
    · rw [t1, t2, i22]
      norm_num
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      rw [unitFrames_dot, Pi.sub_apply, entry, entry, transpose_apply, gram, gram]
    · rw [t0, t1, i02, i22]
      norm_num [k]
    · rw [t0, t2, i02, i22]
      norm_num [k]
    · rw [t1, t2, i22]
      norm_num [k]
  · refine three_pairs (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro i <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      rw [unitFrames_dot, Pi.sub_apply, entry, entry, gram, gram]
    · rw [t0, t1, i00, i02]
      norm_num [k]
    · rw [t0, t2, i00, i02]
      norm_num [k]
    · rw [t1, t2, i22]
      norm_num [k]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [entry, gram, t0, i00]
    simp [k]

/-- On `{0, 1}` with `G s t = 1` and `unitFrames` on `Fin 1`, the constant fields `![1]` and
`![0]` satisfy `Rise` and `Fall`, while the field `(1 - θ s) • ![1] + θ s • ![0]` with `θ 0 = 0`
and `θ s = 1` otherwise fails `Rise`. -/
theorem varying_weight_fails :
    let S : Set ℝ := {0, 1}
    let G : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    let θ : ℝ → ℝ := fun s => if s = 0 then 0 else 1
    let h : ℝ → Fin 1 → ℝ := fun _ => ![1]
    let h' : ℝ → Fin 1 → ℝ := fun _ => ![0]
    Rise S G unitFrames h ∧ Fall S G unitFrames h ∧ Rise S G unitFrames h' ∧
      Fall S G unitFrames h' ∧ ¬ Rise S G unitFrames (fun s => (1 - θ s) • h s + θ s • h' s) := by
  intro S G θ h h'
  refine ⟨fun _ _ _ _ _ i => by simp [G, h], fun _ _ _ _ _ i => by simp [G, h],
    fun _ _ _ _ _ i => by simp [G, h'], fun _ _ _ _ _ i => by simp [G, h'], fun r => ?_⟩
  have r01 := r 0 (by simp [S]) 1 (by simp [S]) one_pos 0
  norm_num [G, θ, h, h', unitFrames, mulVec, dotProduct] at r01

end Geometry

end Max.RemeshingProjectionGramOrderControls

/-- info: 'Max.RemeshingProjectionGramOrderControls.lines_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.lines_attained

/-- info: 'Max.RemeshingProjectionGramOrderControls.open_word_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.open_word_fails

/-- info: 'Max.RemeshingProjectionGramOrderControls.input_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.input_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.cross_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.cross_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.positive_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.positive_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.orthogonal_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.orthogonal_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.realizes_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.realizes_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.rise_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.rise_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.read_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.read_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.periodic_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.periodic_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.fall_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.fall_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.path_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.path_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.fixes_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.fixes_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.into_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.into_needed

/-- info: 'Max.RemeshingProjectionGramOrderControls.varying_weight_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrderControls.varying_weight_fails
