import Max.Remeshing.RemeshingProjectionOrder

/-! # Order certificates from Gram data along a parameter family

Each parameter `s` of a set `S ⊆ ℝ` carries a projector `P s` and fields `b s i` indexed by a
finite type. The matrix function `G` satisfies `⟪b s i, b t j⟫_ℝ = G s t i j` for `s ≤ t` in `S`
and the closed-read theorems never consult it for `t < s`. A frame is a family of coefficient
vectors `F s i`, and a comparison field has coefficients `k s`. Suppose that for every `s ∈ S` the
frame vectors are pairwise `G s s`-orthogonal with positive `G s s`-norms, that for all `s, t ∈ S`
the projector `P t` fixes every `b t j` and sends every `b s j` into the span of `b t`, and that
for `s < t` in `S` the cross entries `F s i ⬝ᵥ (G s t *ᵥ F t j)` are nonnegative and the
comparisons `Rise` and `Fall` hold. Let target `n` of a word be `P (τ (n + 1))` with
`τ (n + 1) ∈ S`, let `τ w.length = a`, let `⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j` for every `j`, and let the
input lie in the span of `b a`. Then the absolute signed read of the word is at most `|c|` times
the norm of `∑ j, k a j • b a j` times the root of twice the loss, and also at most the norm of the
orthogonal projection of `g` onto the span of `b a` times that root. For `a ∈ S` the two constants
agree; for the empty word, where `a ∈ S` need not hold, both bounds are trivial. The helper
`reversed_step` assumes `G t s = (G s t)ᵀ` separately. The weights of the underlying order
certificate are read off `k` at the visited parameters, so `τ w.length = a` makes them periodic. If
`Rise` and `Fall` hold for `h` and for `h'`, they hold for `(1 - θ) • h + θ • h'` with a fixed
`θ ∈ [0, 1]`. Under the same hypotheses except the one on the input, a projector `Q` that commutes with
every `P t` for `t ∈ S` and fixes `g`, such that every field fixed by both `P a` and `Q` lies in
the span of `b a`, gives the same bound for every input fixed by `P a`.
-/

namespace Max.RemeshingProjectionGramOrder

open RemeshingProjectionCycle RemeshingProjectionOrder Matrix
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

section Frames

/-- The span of finitely many fields has an orthogonal projection. -/
instance spanHasOrthogonalProjection (b : ι → H) :
    (Submodule.span ℝ (Set.range b)).HasOrthogonalProjection := by
  haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  infer_instance

/-- If the members of an orthogonal family `e` of nonzero fields lie in the span of `b`, the two
spans agree. -/
theorem span_eq_of_orthogonal (b e : ι → H) (mem : ∀ i, e i ∈ Submodule.span ℝ (Set.range b))
    (orthogonal : ∀ i i', i ≠ i' → ⟪e i, e i'⟫_ℝ = 0) (nonzero : ∀ i, e i ≠ 0) :
    Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range b) := by
  haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)) ?_
  rw [finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero nonzero
    (fun i i' h => orthogonal i i' h))]
  exact finrank_range_le_card b

/-- For an orthonormal family `φ` and a field `y` in its span, `∑ j, ⟪φ j, y⟫_ℝ • φ j = y`. -/
theorem expand {φ : ι → H} (orthonormal : Orthonormal ℝ φ) {y : H}
    (mem : y ∈ Submodule.span ℝ (Set.range φ)) : ∑ j, ⟪φ j, y⟫_ℝ • φ j = y := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  exact Finset.sum_congr rfl fun j _ => by rw [orthonormal.inner_right_fintype]

/-- The family `e` with every member divided by its norm. -/
noncomputable def normalize (e : ι → H) (i : ι) : H := ‖e i‖⁻¹ • e i

omit [Fintype ι] in
theorem normalize_orthonormal [DecidableEq ι] {e : ι → H}
    (orthogonal : ∀ i i', i ≠ i' → ⟪e i, e i'⟫_ℝ = 0) (nonzero : ∀ i, e i ≠ 0) :
    Orthonormal ℝ (normalize e) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [normalize, real_inner_smul_left, real_inner_smul_right]
  split_ifs with h
  · subst h
    have n := norm_ne_zero_iff.mpr (nonzero i)
    rw [real_inner_self_eq_norm_sq]
    field_simp
  · rw [orthogonal i j h, mul_zero, mul_zero]

omit [Fintype ι] in
theorem span_normalize {e : ι → H} (nonzero : ∀ i, e i ≠ 0) :
    Submodule.span ℝ (Set.range (normalize e)) = Submodule.span ℝ (Set.range e) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
    have h : e i = ‖e i‖ • normalize e i := by
      rw [normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzero i)), one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [Fintype ι] in
theorem crossGram_transpose (ψ φ : ι → H) : (crossGram ψ φ)ᵀ = crossGram φ ψ := by
  ext i j
  simp [real_inner_comm]

private theorem gram_mulVec {φ ψ : ι → H} (orthonormal : Orthonormal ℝ φ) {y : H}
    (mem : y ∈ Submodule.span ℝ (Set.range φ)) (c : ℝ) (i : ι) :
    (crossGram ψ φ *ᵥ fun j => c * ⟪φ j, y⟫_ℝ) i = c * ⟪ψ i, y⟫_ℝ := by
  conv_rhs => rw [← expand orthonormal mem]
  simp only [mulVec, dotProduct, crossGram_apply, inner_sum, real_inner_smul_right,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Frames

section Words

/-- Target `n` of the word is `P (τ (n + 1))`, and every `τ (n + 1)` with `n` below the word
length lies in `S`. -/
def Visits (S : Set ℝ) (P : ℝ → Projection H) (τ : ℕ → ℝ) (w : List (Projection H)) : Prop :=
  ∀ n (hn : n < w.length), τ (n + 1) ∈ S ∧ w[n] = P (τ (n + 1))

private theorem start_mem {S : Set ℝ} {P : ℝ → Projection H} {τ : ℕ → ℝ}
    {w : List (Projection H)} {a : ℝ} (visits : Visits S P τ w) (closed : τ w.length = a)
    (h : 0 < w.length) : a ∈ S := by
  have mem := (visits (w.length - 1) (by omega)).1
  rwa [Nat.sub_add_cancel h, closed] at mem

private theorem empty_bound (g x : H) {K : ℝ} (hK : 0 ≤ K) :
    |⟪g, wordMap [] x - x⟫_ℝ| ≤ K * Real.sqrt (2 * loss [] x) := by
  rw [wordMap_nil, sub_self, inner_zero_right, abs_zero]
  positivity

variable [DecidableEq ι]

private theorem core (S : Set ℝ) (P : ℝ → Projection H) (e : ℝ → ι → H) (q : ℝ → H)
    (orthogonal : ∀ s ∈ S, ∀ i i', i ≠ i' → ⟪e s i, e s i'⟫_ℝ = 0)
    (nonzero : ∀ s ∈ S, ∀ i, e s i ≠ 0)
    (fixes : ∀ t ∈ S, ∀ i, P t (e t i) = e t i)
    (into : ∀ s ∈ S, ∀ t ∈ S, ∀ j, P t (e s j) ∈ Submodule.span ℝ (Set.range (e t)))
    (crossAll : ∀ s ∈ S, ∀ t ∈ S, ∀ i j, 0 ≤ ⟪e s i, e t j⟫_ℝ)
    (field : ∀ s ∈ S, q s ∈ Submodule.span ℝ (Set.range (e s)))
    (compare : ∀ s ∈ S, ∀ t ∈ S, ∀ i, 0 ≤ ⟪e t i, q t - q s⟫_ℝ)
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H) (hc : 0 ≤ c) (ha : a ∈ S)
    (visits : Visits S P τ w) (closed : τ w.length = a)
    (read : ∀ i, ⟪g, e a i⟫_ℝ = c * ⟪q a, e a i⟫_ℝ)
    (input : x ∈ Submodule.span ℝ (Set.range (e a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ c * ‖q a‖ * Real.sqrt (2 * loss w x) := by
  set σ : ℕ → ℝ := fun n => if n = 0 then a else τ n with hσ
  have σ0 : σ 0 = a := if_pos rfl
  have σsucc (n : ℕ) : σ (n + 1) = τ (n + 1) := if_neg (Nat.succ_ne_zero n)
  have σlen : σ w.length = a := by
    by_cases h : w.length = 0
    · rw [h, σ0]
    · simp only [hσ, if_neg h]
      exact closed
  have σmem (n : ℕ) (hn : n ≤ w.length) : σ n ∈ S := by
    rcases n with _ | n
    · rw [σ0]
      exact ha
    · rw [σsucc]
      exact (visits n (by omega)).1
  set φ : ℕ → ι → H := fun n => normalize (e (σ n)) with hφ
  set p : ℕ → ι → ℝ := fun n j => c * ⟪φ n j, q (σ n)⟫_ℝ with hp
  have orth (n : ℕ) (hn : n ≤ w.length) : Orthonormal ℝ (φ n) :=
    normalize_orthonormal (orthogonal _ (σmem n hn)) (nonzero _ (σmem n hn))
  have spanφ (n : ℕ) (hn : n ≤ w.length) :
      Submodule.span ℝ (Set.range (φ n)) = Submodule.span ℝ (Set.range (e (σ n))) :=
    span_normalize (nonzero _ (σmem n hn))
  have qmem (n : ℕ) (hn : n ≤ w.length) : q (σ n) ∈ Submodule.span ℝ (Set.range (φ n)) := by
    rw [spanφ n hn]
    exact field _ (σmem n hn)
  have target (n : ℕ) (hn : n < w.length) : w[n] = P (σ (n + 1)) := by
    rw [σsucc]
    exact (visits n hn).2
  have scaled (n : ℕ) (i : ι) (y : H) : ⟪φ n i, y⟫_ℝ = ‖e (σ n) i‖⁻¹ * ⟪e (σ n) i, y⟫_ℝ :=
    real_inner_smul_left _ _ _
  have bound := closed_read_le_of_frames w φ p g x orth (by simp only [hφ, σlen, σ0])
    (fun n hn i => by
      rw [target n hn]
      change P _ (‖e (σ (n + 1)) i‖⁻¹ • e (σ (n + 1)) i) = _
      rw [map_smul, fixes _ (σmem (n + 1) hn) i]
      rfl)
    (fun n hn j => by
      rw [target n hn, spanφ (n + 1) hn]
      change P _ (‖e (σ n) j‖⁻¹ • e (σ n) j) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (into _ (σmem n hn.le) _ (σmem (n + 1) hn) j))
    (fun n hn i j => by
      rw [crossGram_apply, scaled, real_inner_comm, scaled]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg
        (inv_nonneg.mpr (norm_nonneg _)) (crossAll _ (σmem n hn.le) _ (σmem (n + 1) hn) j i)))
    (fun n hn i => by
      change (crossGram (φ (n + 1)) (φ n) *ᵥ fun j => c * ⟪φ n j, q (σ n)⟫_ℝ) i ≤
        c * ⟪φ (n + 1) i, q (σ (n + 1))⟫_ℝ
      rw [gram_mulVec (orth n hn.le) (qmem n hn.le)]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have h := compare _ (σmem n hn.le) _ (σmem (n + 1) hn) i
      have d : 0 ≤ ⟪φ (n + 1) i, q (σ (n + 1)) - q (σ n)⟫_ℝ := by
        rw [scaled]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h
      rw [inner_sub_right] at d
      linarith)
    (fun n hn j => by
      change ((crossGram (φ (n + 1)) (φ n))ᵀ *ᵥ
        fun i => c * ⟪φ (n + 1) i, q (σ (n + 1))⟫_ℝ) j ≤ c * ⟪φ n j, q (σ n)⟫_ℝ
      rw [crossGram_transpose, gram_mulVec (orth (n + 1) hn) (qmem (n + 1) hn)]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have h := compare _ (σmem (n + 1) hn) _ (σmem n hn.le) j
      have d : 0 ≤ ⟪φ n j, q (σ n) - q (σ (n + 1))⟫_ℝ := by
        rw [scaled]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h
      rw [inner_sub_right] at d
      linarith)
    (by simp only [hp, hφ, σlen, σ0])
    (fun j => by
      change ⟪g, ‖e (σ 0) j‖⁻¹ • e (σ 0) j⟫_ℝ = c * ⟪φ 0 j, q (σ 0)⟫_ℝ
      rw [scaled, real_inner_smul_right, σ0, read, real_inner_comm (q a)]
      ring)
    (by rw [spanφ 0 (Nat.zero_le _), σ0]; exact input)
  have field0 : ∑ j, p 0 j • φ 0 j = c • q a := by
    simp only [hp, ← smul_smul, ← Finset.smul_sum]
    rw [expand (orth 0 (Nat.zero_le _)) (qmem 0 (Nat.zero_le _)), σ0]
  rwa [field0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at bound

/-- For every `s ∈ S` let the fields `e s i` be nonzero and pairwise orthogonal for distinct `i`
and let `q s` lie in the span of `e s`. For all `s, t ∈ S` let `P t` fix every `e t i` and send
every `e s j` into the span of `e t`. For all `s < t` in `S` let `0 ≤ ⟪e s i, e t j⟫_ℝ`,
`0 ≤ ⟪e t i, q t - q s⟫_ℝ` and `0 ≤ ⟪e s i, q s - q t⟫_ℝ` for all `i` and `j`. Let
`Visits S P τ w`, `τ w.length = a`, `⟪g, e a i⟫_ℝ = c * ⟪q a, e a i⟫_ℝ` for every `i`, and let `x`
lie in the span of `e a`. Then the absolute signed read of `g` is at most `|c| * ‖q a‖` times the
root of twice the loss. -/
theorem closed_read_le_of_orthogonal (S : Set ℝ) (P : ℝ → Projection H) (e : ℝ → ι → H)
    (q : ℝ → H) (orthogonal : ∀ s ∈ S, ∀ i i', i ≠ i' → ⟪e s i, e s i'⟫_ℝ = 0)
    (nonzero : ∀ s ∈ S, ∀ i, e s i ≠ 0)
    (fixes : ∀ t ∈ S, ∀ i, P t (e t i) = e t i)
    (into : ∀ s ∈ S, ∀ t ∈ S, ∀ j, P t (e s j) ∈ Submodule.span ℝ (Set.range (e t)))
    (cross : ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i j, 0 ≤ ⟪e s i, e t j⟫_ℝ)
    (field : ∀ s ∈ S, q s ∈ Submodule.span ℝ (Set.range (e s)))
    (rise : ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i, 0 ≤ ⟪e t i, q t - q s⟫_ℝ)
    (fall : ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i, 0 ≤ ⟪e s i, q s - q t⟫_ℝ)
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits S P τ w) (closed : τ w.length = a)
    (read : ∀ i, ⟪g, e a i⟫_ℝ = c * ⟪q a, e a i⟫_ℝ)
    (input : x ∈ Submodule.span ℝ (Set.range (e a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ |c| * ‖q a‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_bound g x (by positivity)
  have ha := start_mem visits closed h
  have crossAll : ∀ s ∈ S, ∀ t ∈ S, ∀ i j, 0 ≤ ⟪e s i, e t j⟫_ℝ := by
    intro s hs t ht i j
    rcases lt_trichotomy s t with hst | rfl | hst
    · exact cross s hs t ht hst i j
    · by_cases hij : i = j
      · rw [hij, real_inner_self_eq_norm_sq]
        positivity
      · rw [orthogonal s hs i j hij]
    · rw [real_inner_comm]
      exact cross t ht s hs hst j i
  have compare : ∀ s ∈ S, ∀ t ∈ S, ∀ i, 0 ≤ ⟪e t i, q t - q s⟫_ℝ := by
    intro s hs t ht i
    rcases lt_trichotomy s t with hst | rfl | hst
    · exact rise s hs t ht hst i
    · rw [sub_self, inner_zero_right]
    · exact fall t ht s hs hst i
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact core S P e q orthogonal nonzero fixes into crossAll field compare w τ a c g x hc ha
      visits closed read input
  · have flipped := core S P e q orthogonal nonzero fixes into crossAll field compare w τ a (-c)
      (-g) x (by linarith) ha visits closed
      (fun i => by rw [inner_neg_left, read, neg_mul]) input
    rw [abs_of_neg hc]
    rwa [inner_neg_left, abs_neg] at flipped

end Words

section Gram

/-- `⟪b s i, b t j⟫_ℝ = G s t i j` for all `s ≤ t` in `S` and all `i` and `j`. -/
def Realizes (S : Set ℝ) (b : ℝ → ι → H) (G : ℝ → ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≤ t → ∀ i j, ⟪b s i, b t j⟫_ℝ = G s t i j

/-- `F s i ⬝ᵥ (G s s *ᵥ F s i') = 0` for every `s ∈ S` and all `i ≠ i'`. -/
def OrthogonalFrames (S : Set ℝ) (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) : Prop :=
  ∀ s ∈ S, ∀ i i', i ≠ i' → F s i ⬝ᵥ (G s s *ᵥ F s i') = 0

/-- `0 < F s i ⬝ᵥ (G s s *ᵥ F s i)` for every `s ∈ S` and every `i`. -/
def PositiveFrames (S : Set ℝ) (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) : Prop :=
  ∀ s ∈ S, ∀ i, 0 < F s i ⬝ᵥ (G s s *ᵥ F s i)

/-- For every `t ∈ S`, `P t` fixes every `b t j`. -/
def Fixes (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H) : Prop :=
  ∀ t ∈ S, ∀ j, P t (b t j) = b t j

/-- For all `s, t ∈ S`, `P t` sends every `b s j` into the span of `b t`. -/
def Into (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ j, P t (b s j) ∈ Submodule.span ℝ (Set.range (b t))

/-- `0 ≤ F s i ⬝ᵥ (G s t *ᵥ F t j)` for all `s < t` in `S` and all `i` and `j`. -/
def CrossNonneg (S : Set ℝ) (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i j, 0 ≤ F s i ⬝ᵥ (G s t *ᵥ F t j)

/-- `0 ≤ F t i ⬝ᵥ (G t t *ᵥ k t - (G s t)ᵀ *ᵥ k s)` for all `s < t` in `S` and every `i`. -/
def Rise (S : Set ℝ) (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i, 0 ≤ F t i ⬝ᵥ (G t t *ᵥ k t - (G s t)ᵀ *ᵥ k s)

/-- `0 ≤ F s i ⬝ᵥ (G s s *ᵥ k s - G s t *ᵥ k t)` for all `s < t` in `S` and every `i`. -/
def Fall (S : Set ℝ) (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s < t → ∀ i, 0 ≤ F s i ⬝ᵥ (G s s *ᵥ k s - G s t *ᵥ k t)

/-- If `⟪b i, b' j⟫_ℝ = M i j` for all `i` and `j`, then
`⟪∑ l, u l • b l, ∑ m, v m • b' m⟫_ℝ = u ⬝ᵥ (M *ᵥ v)`. -/
theorem inner_sum_sum (b b' : ι → H) (M : Matrix ι ι ℝ) (hM : ∀ i j, ⟪b i, b' j⟫_ℝ = M i j)
    (u v : ι → ℝ) : ⟪∑ l, u l • b l, ∑ m, v m • b' m⟫_ℝ = u ⬝ᵥ (M *ᵥ v) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hM, dotProduct,
    mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

/-- For `a ∈ S` and `Realizes S b G`, the squared norm of `∑ j, k a j • b a j` is
`k a ⬝ᵥ (G a a *ᵥ k a)`. -/
theorem norm_field_sq {S : Set ℝ} {b : ℝ → ι → H} {G : ℝ → ℝ → Matrix ι ι ℝ}
    (realizes : Realizes S b G) {a : ℝ} (ha : a ∈ S) (k : ℝ → ι → ℝ) :
    ‖∑ j, k a j • b a j‖ ^ 2 = k a ⬝ᵥ (G a a *ᵥ k a) := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_sum _ _ _ (realizes a ha a ha le_rfl)]

/-- For `a ∈ S`, `Realizes S b G`, and `⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j` for every `j`, the
orthogonal projection of `g` onto the span of `b a` is `c • ∑ j, k a j • b a j`. -/
theorem starProjection_eq {S : Set ℝ} {b : ℝ → ι → H} {G : ℝ → ℝ → Matrix ι ι ℝ}
    (realizes : Realizes S b G) {a : ℝ} (ha : a ∈ S) (k : ℝ → ι → ℝ) (c : ℝ) (g : H)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j) :
    (Submodule.span ℝ (Set.range (b a))).starProjection g = c • ∑ j, k a j • b a j := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))) fun y hy => ?_
  refine Submodule.span_induction (fun z hz => ?_) (by simp) (fun u v _ _ hu hv => by
    rw [inner_add_right, hu, hv, add_zero]) (fun r u _ hu => by
    rw [real_inner_smul_right, hu, mul_zero]) hy
  obtain ⟨j, rfl⟩ := hz
  have hj : ⟪∑ l, k a l • b a l, b a j⟫_ℝ = (G a a *ᵥ k a) j := by
    simp only [sum_inner, real_inner_smul_left, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => by
      rw [real_inner_comm, realizes a ha a ha le_rfl]
      ring
  rw [inner_sub_left, real_inner_smul_left, hj, read, sub_self]

omit [Fintype ι] in
/-- Under `Realizes S b G`, for `a ∈ S` the matrix `G a a` is symmetric, and for `s ≤ t` in `S`,
`⟪b t i, b s j⟫_ℝ = G s t j i`. -/
theorem realizes_swap {S : Set ℝ} {b : ℝ → ι → H} {G : ℝ → ℝ → Matrix ι ι ℝ}
    (realizes : Realizes S b G) :
    (∀ a ∈ S, (G a a)ᵀ = G a a) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≤ t → ∀ i j, ⟪b t i, b s j⟫_ℝ = G s t j i := by
  refine ⟨fun a ha => ?_, fun s hs t ht hst i j => ?_⟩
  · ext i j
    rw [transpose_apply, ← realizes a ha a ha le_rfl, ← realizes a ha a ha le_rfl,
      real_inner_comm]
  · rw [real_inner_comm, realizes s hs t ht hst]

/-- If `G t s = (G s t)ᵀ`, the forward and backward comparisons of the step from `t` to `s`,
written in the forms of `Rise` and `Fall` for the pair `(t, s)`, are the `Fall` and `Rise`
expressions for the pair `(s, t)`, and the cross entries of `(t, s)` are those of `(s, t)`
transposed. -/
theorem reversed_step (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ) (s t : ℝ)
    (sym : G t s = (G s t)ᵀ) (i j : ι) :
    F s i ⬝ᵥ (G s s *ᵥ k s - (G t s)ᵀ *ᵥ k t) = F s i ⬝ᵥ (G s s *ᵥ k s - G s t *ᵥ k t) ∧
      F t i ⬝ᵥ (G t t *ᵥ k t - G t s *ᵥ k s) = F t i ⬝ᵥ (G t t *ᵥ k t - (G s t)ᵀ *ᵥ k s) ∧
      F t j ⬝ᵥ (G t s *ᵥ F s i) = F s i ⬝ᵥ (G s t *ᵥ F t j) := by
  rw [sym, transpose_transpose]
  refine ⟨rfl, rfl, ?_⟩
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- For `Fin 2` frames, `Realizes S b G` and `F s 0 ⬝ᵥ (G s s *ᵥ F s 1) = 0` for every `s ∈ S`
give `OrthogonalFrames S G F`. -/
theorem orthogonalFrames_of_two {S : Set ℝ} {b : ℝ → Fin 2 → H}
    {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} (realizes : Realizes S b G)
    (F : ℝ → Fin 2 → Fin 2 → ℝ) (zero : ∀ s ∈ S, F s 0 ⬝ᵥ (G s s *ᵥ F s 1) = 0) :
    OrthogonalFrames S G F := by
  intro s hs i i' hii
  have symm := (realizes_swap realizes).1 s hs
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hii
  · exact zero s hs
  · change F s 1 ⬝ᵥ (G s s *ᵥ F s 0) = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
    exact zero s hs
  · exact absurd rfl hii

/-- For `0 ≤ θ ≤ 1`, `Rise S G F h` and `Rise S G F h'` give `Rise` for
`fun s => (1 - θ) • h s + θ • h' s`. -/
theorem rise_convex {S : Set ℝ} {G : ℝ → ℝ → Matrix ι ι ℝ} {F : ℝ → ι → ι → ℝ}
    {h h' : ℝ → ι → ℝ} {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (rh : Rise S G F h)
    (rh' : Rise S G F h') : Rise S G F (fun s => (1 - θ) • h s + θ • h' s) := by
  intro s hs t ht hst i
  have split : F t i ⬝ᵥ (G t t *ᵥ ((1 - θ) • h t + θ • h' t) -
      (G s t)ᵀ *ᵥ ((1 - θ) • h s + θ • h' s)) =
      (1 - θ) * (F t i ⬝ᵥ (G t t *ᵥ h t - (G s t)ᵀ *ᵥ h s)) +
        θ * (F t i ⬝ᵥ (G t t *ᵥ h' t - (G s t)ᵀ *ᵥ h' s)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [split]
  exact add_nonneg (mul_nonneg (by linarith) (rh s hs t ht hst i))
    (mul_nonneg θ0 (rh' s hs t ht hst i))

/-- For `0 ≤ θ ≤ 1`, `Fall S G F h` and `Fall S G F h'` give `Fall` for
`fun s => (1 - θ) • h s + θ • h' s`. -/
theorem fall_convex {S : Set ℝ} {G : ℝ → ℝ → Matrix ι ι ℝ} {F : ℝ → ι → ι → ℝ}
    {h h' : ℝ → ι → ℝ} {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (fh : Fall S G F h)
    (fh' : Fall S G F h') : Fall S G F (fun s => (1 - θ) • h s + θ • h' s) := by
  intro s hs t ht hst i
  have split : F s i ⬝ᵥ (G s s *ᵥ ((1 - θ) • h s + θ • h' s) -
      G s t *ᵥ ((1 - θ) • h t + θ • h' t)) =
      (1 - θ) * (F s i ⬝ᵥ (G s s *ᵥ h s - G s t *ᵥ h t)) +
        θ * (F s i ⬝ᵥ (G s s *ᵥ h' s - G s t *ᵥ h' t)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [split]
  exact add_nonneg (mul_nonneg (by linarith) (fh s hs t ht hst i))
    (mul_nonneg θ0 (fh' s hs t ht hst i))

variable [DecidableEq ι]

/-- Assume `Realizes S b G`, `OrthogonalFrames S G F`, `PositiveFrames S G F`, `Fixes S P b`,
`Into S P b`, `CrossNonneg S G F`, `Rise S G F k`, `Fall S G F k`, `Visits S P τ w`,
`τ w.length = a`, `⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j` for every `j`, and let `x` lie in the
span of `b a`. Then the absolute signed read of `g` is at most `|c|` times the norm of
`∑ j, k a j • b a j` times the root of twice the loss. -/
theorem closed_read_le_of_gram (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H)
    (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ)
    (realizes : Realizes S b G) (orthogonal : OrthogonalFrames S G F)
    (positive : PositiveFrames S G F) (fixes : Fixes S P b) (into : Into S P b)
    (cross : CrossNonneg S G F) (rise : Rise S G F k) (fall : Fall S G F k)
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits S P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j)
    (input : x ∈ Submodule.span ℝ (Set.range (b a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ |c| * ‖∑ j, k a j • b a j‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_bound g x (by positivity)
  have ha := start_mem visits closed h
  set e : ℝ → ι → H := fun s i => ∑ l, F s i l • b s l with he
  set q : ℝ → H := fun s => ∑ l, k s l • b s l with hq
  have frame (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S) (hst : s ≤ t) (u v : ι → ℝ) :
      ⟪∑ l, u l • b s l, ∑ m, v m • b t m⟫_ℝ = u ⬝ᵥ (G s t *ᵥ v) :=
    inner_sum_sum _ _ _ (realizes s hs t ht hst) u v
  have orth (s : ℝ) (hs : s ∈ S) (i i' : ι) (hii : i ≠ i') : ⟪e s i, e s i'⟫_ℝ = 0 := by
    rw [he, frame s hs s hs le_rfl]
    exact orthogonal s hs i i' hii
  have nonzero (s : ℝ) (hs : s ∈ S) (i : ι) : e s i ≠ 0 := by
    intro zero
    have pos := positive s hs i
    rw [← frame s hs s hs le_rfl] at pos
    change 0 < ⟪e s i, e s i⟫_ℝ at pos
    rw [zero, inner_zero_left] at pos
    exact lt_irrefl 0 pos
  have mem (s : ℝ) (y : ι → ℝ) :
      ∑ l, y l • b s l ∈ Submodule.span ℝ (Set.range (b s)) :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have spans (s : ℝ) (hs : s ∈ S) :
      Submodule.span ℝ (Set.range (e s)) = Submodule.span ℝ (Set.range (b s)) :=
    span_eq_of_orthogonal (b s) (e s) (fun i => mem s (F s i)) (orth s hs) (nonzero s hs)
  have apply (s t : ℝ) (y : ι → ℝ) :
      P t (∑ l, y l • b s l) = ∑ l, y l • P t (b s l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  have mixed (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S) (hst : s ≤ t) (i : ι) :
      ⟪e t i, q s⟫_ℝ = F t i ⬝ᵥ ((G s t)ᵀ *ᵥ k s) := by
    rw [real_inner_comm, he, hq, frame s hs t ht hst, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm]
  have bound := closed_read_le_of_orthogonal S P e q orth nonzero
    (fun t ht i => by
      rw [he, apply]
      exact Finset.sum_congr rfl fun l _ => by rw [fixes t ht l])
    (fun s hs t ht j => by
      rw [spans t ht, he, apply]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (into s hs t ht l))
    (fun s hs t ht hst i j => by
      rw [he, frame s hs t ht hst.le]
      exact cross s hs t ht hst i j)
    (fun s hs => by rw [spans s hs]; exact mem s (k s))
    (fun s hs t ht hst i => by
      rw [inner_sub_right, mixed s hs t ht hst.le, he, hq, frame t ht t ht le_rfl,
        ← dotProduct_sub]
      exact rise s hs t ht hst i)
    (fun s hs t ht hst i => by
      rw [inner_sub_right, he, hq, frame s hs s hs le_rfl, frame s hs t ht hst.le,
        ← dotProduct_sub]
      exact fall s hs t ht hst i)
    w τ a c g x visits closed
    (fun i => by
      have left : ⟪g, e a i⟫_ℝ = c * (F a i ⬝ᵥ (G a a *ᵥ k a)) := by
        simp only [he, inner_sum, real_inner_smul_right, read, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [left, real_inner_comm, he, hq, frame a ha a ha le_rfl])
    (by rw [spans a ha]; exact input)
  exact bound

/-- Assume `Realizes S b G`, `OrthogonalFrames S G F`, `PositiveFrames S G F`, `Fixes S P b`,
`Into S P b`, `CrossNonneg S G F`, `Rise S G F k`, `Fall S G F k`, `Visits S P τ w`,
`τ w.length = a`, `⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j` for every `j`, and let `x` lie in the
span of `b a`. Then the absolute signed read of `g` is at most the norm of the orthogonal
projection of `g` onto the span of `b a` times the root of twice the loss. -/
theorem closed_read_le_of_gram_projection (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H)
    (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ)
    (realizes : Realizes S b G) (orthogonal : OrthogonalFrames S G F)
    (positive : PositiveFrames S G F) (fixes : Fixes S P b) (into : Into S P b)
    (cross : CrossNonneg S G F) (rise : Rise S G F k) (fall : Fall S G F k)
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits S P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j)
    (input : x ∈ Submodule.span ℝ (Set.range (b a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_bound g x (norm_nonneg _)
  rw [starProjection_eq realizes (start_mem visits closed h) k c g read, norm_smul,
    Real.norm_eq_abs]
  exact closed_read_le_of_gram S P b G F k realizes orthogonal positive fixes into cross rise fall
    w τ a c g x visits closed read input

/-- Assume `0 ≤ θ ≤ 1`, `Realizes S b G`, `OrthogonalFrames S G F`, `PositiveFrames S G F`,
`Fixes S P b`, `Into S P b`, `CrossNonneg S G F`, `Rise` and `Fall` for `h` and for `h'`,
`Visits S P τ w`, `τ w.length = a`, `⟪g, b a j⟫_ℝ = c * (G a a *ᵥ ((1 - θ) • h a + θ • h' a)) j`
for every `j`, and let `x` lie in the span of `b a`. Then the absolute signed read of `g` is at
most `|c|` times the norm of `∑ j, ((1 - θ) • h a + θ • h' a) j • b a j` times the root of twice
the loss. -/
theorem closed_read_le_of_two_fields (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H)
    (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (h h' : ℝ → ι → ℝ) (θ : ℝ)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (realizes : Realizes S b G) (orthogonal : OrthogonalFrames S G F)
    (positive : PositiveFrames S G F) (fixes : Fixes S P b) (into : Into S P b)
    (cross : CrossNonneg S G F) (riseh : Rise S G F h) (fallh : Fall S G F h)
    (riseh' : Rise S G F h') (fallh' : Fall S G F h')
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits S P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * (G a a *ᵥ ((1 - θ) • h a + θ • h' a)) j)
    (input : x ∈ Submodule.span ℝ (Set.range (b a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      |c| * ‖∑ j, ((1 - θ) • h a + θ • h' a) j • b a j‖ * Real.sqrt (2 * loss w x) :=
  closed_read_le_of_gram S P b G F (fun s => (1 - θ) • h s + θ • h' s) realizes orthogonal
    positive fixes into cross (rise_convex θ0 θ1 riseh riseh') (fall_convex θ0 θ1 fallh fallh')
    w τ a c g x visits closed read input

omit [Fintype ι] [DecidableEq ι] in
/-- If the projector `Q` commutes with every `P t` for `t ∈ S`, fixes every `b s j` for
`s ∈ S`, and every field fixed by both `P t` and `Q` lies in the span of `b t` for `t ∈ S`, then
`Into S P b`. -/
theorem into_of_commuting (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H)
    (Q : Projection H) (commute : ∀ t ∈ S, ∀ y, Q (P t y) = P t (Q y))
    (odd : ∀ s ∈ S, ∀ j, Q (b s j) = b s j)
    (spanned : ∀ t ∈ S, ∀ y, P t y = y → Q y = y → y ∈ Submodule.span ℝ (Set.range (b t))) :
    Into S P b := by
  intro s hs t ht j
  refine spanned t ht _ ((P t).idempotent _) ?_
  rw [commute t ht, odd s hs]

/-- Assume `Realizes S b G`, `OrthogonalFrames S G F`, `PositiveFrames S G F`, `Fixes S P b`,
`Into S P b`, `CrossNonneg S G F`, `Rise S G F k`, `Fall S G F k`, `Visits S P τ w`,
`τ w.length = a`, and `⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j` for every `j`. Let the projector `Q`
commute with every `P t` for `t ∈ S`, let `Q g = g`, let every field fixed by both `P a` and `Q`
lie in the span of `b a`, and let `P a x = x`. Then the absolute signed read of `g` is at most
`|c|` times the norm of `∑ j, k a j • b a j` times the root of twice the loss. -/
theorem closed_read_le_of_gram_commuting (S : Set ℝ) (P : ℝ → Projection H) (b : ℝ → ι → H)
    (G : ℝ → ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ) (k : ℝ → ι → ℝ)
    (realizes : Realizes S b G) (orthogonal : OrthogonalFrames S G F)
    (positive : PositiveFrames S G F) (fixes : Fixes S P b) (into : Into S P b)
    (cross : CrossNonneg S G F) (rise : Rise S G F k) (fall : Fall S G F k)
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits S P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * (G a a *ᵥ k a) j) (Q : Projection H)
    (commute : ∀ t ∈ S, ∀ y, Q (P t y) = P t (Q y)) (fixed : Q g = g)
    (spanned : ∀ y, P a y = y → Q y = y → y ∈ Submodule.span ℝ (Set.range (b a)))
    (base : P a x = x) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ |c| * ‖∑ j, k a j • b a j‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_bound g x (by positivity)
  have ha := start_mem visits closed h
  have inside : Q x ∈ Submodule.span ℝ (Set.range (b a)) :=
    spanned _ (by rw [← commute a ha, base]) (Q.idempotent x)
  refine read_le_of_commuting Q w g x _ (by positivity) (fun p hp y => ?_) fixed
    (closed_read_le_of_gram S P b G F k realizes orthogonal positive fixes into cross rise fall
      w τ a c g (Q x) visits closed read inside)
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
  rw [(visits n hn).2]
  exact commute _ (visits n hn).1 y

end Gram

end Max.RemeshingProjectionGramOrder

/-- info: 'Max.RemeshingProjectionGramOrder.closed_read_le_of_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrder.closed_read_le_of_orthogonal

/-- info: 'Max.RemeshingProjectionGramOrder.closed_read_le_of_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrder.closed_read_le_of_gram

/-- info: 'Max.RemeshingProjectionGramOrder.closed_read_le_of_gram_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrder.closed_read_le_of_gram_projection

/-- info: 'Max.RemeshingProjectionGramOrder.starProjection_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrder.starProjection_eq

/-- info: 'Max.RemeshingProjectionGramOrder.closed_read_le_of_two_fields' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrder.closed_read_le_of_two_fields

/-- info: 'Max.RemeshingProjectionGramOrder.closed_read_le_of_gram_commuting' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionGramOrder.closed_read_le_of_gram_commuting
