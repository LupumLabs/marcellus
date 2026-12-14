import Max.Arithmetic.DyadicJetCard
import Max.Arithmetic.MinorDenominators

/-!
# One bit of determinant loss

After excluding deeper poles, the simple poles are precisely the ones
of twice the matrix reduced modulo two. A nonzero column then determines
every other nonzero column if and only if all binary pairs vanish.
-/

namespace Max.Arithmetic.MinorResidues

open DyadicJetIntegral DyadicJetQuotient DyadicJetCard MinorDenominators Matrix

set_option autoImplicit false

noncomputable section

private def residue : R →+* ZMod 2 :=
  (residues 1).symm.toRingHom.comp (Ideal.Quotient.mk _)

private theorem residue_zero (x : R) :
    residue x = 0 ↔ (2 : R)^1 ∣ x := by
  change (residues 1).symm (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (residues 1).symm.injective, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

private def twice (x : ℚ) (h : -1 ≤ padicValRat 2 x) : R :=
  ⟨2*x, by
    change 0 ≤ padicValRat 2 (2*x)
    by_cases z : x = 0
    · simp [z]
    rw [padicValRat.mul (by norm_num) z, two]
    omega⟩

private theorem scaled_zero (q : ℚ) (x : R) (hx : (x : ℚ) = 2*q) :
    residue x = 0 ↔ 0 ≤ padicValRat 2 q := by
  by_cases z : q = 0
  · simp [show x = 0 from Subtype.ext (by simpa [z] using hx), z]
  rw [residue_zero, pow_dvd_iff (by rw [hx]; exact mul_ne_zero (by norm_num) z),
    hx, padicValRat.mul (by norm_num) z, two]
  omega

private theorem pair (a b c d : ℚ) (ha : -1 ≤ padicValRat 2 a) (hb : -1 ≤ padicValRat 2 b)
    (hc : -1 ≤ padicValRat 2 c) (hd : -1 ≤ padicValRat 2 d) :
    -1 ≤ padicValRat 2 (a*d-b*c) ↔
    (padicValRat 2 a = -1 ∧ padicValRat 2 d = -1 ↔
     padicValRat 2 b = -1 ∧ padicValRat 2 c = -1) := by
  have scale (q : ℚ) : -1 ≤ padicValRat 2 q ↔ 0 ≤ padicValRat 2 (2*q) := by
    by_cases z : q = 0
    · simp [z]
    rw [padicValRat.mul (by norm_num) z, two]
    omega
  have nz (x : ℚ) (h : -1 ≤ padicValRat 2 x) :
      padicValRat 2 x = -1 ↔ residue (twice x h) ≠ 0 := by
    rw [Ne, scaled_zero x _ rfl]
    omega
  have binary : ∀ x y : ZMod 2, x = y ↔ (x ≠ 0 ↔ y ≠ 0) := by decide
  rw [scale, ← scaled_zero _ (twice a ha * twice d hd - twice b hb * twice c hc)
      (by change 2*a*(2*d) - 2*b*(2*c) = 2*(2*(a*d-b*c)); ring),
    map_sub, map_mul, map_mul, sub_eq_zero, binary, mul_ne_zero_iff, mul_ne_zero_iff,
    nz a ha, nz b hb, nz c hc, nz d hd]

variable {ι κ : Type*}

/-- The common row numbering is part of the input. -/
def support (A : Matrix ι κ ℚ) (j : κ) : Set ι := {i | padicValRat 2 (A i j) = -1}

/-- Every column is integral or has exactly this simple-pole pattern. -/
def Fits (A : Matrix ι κ ℚ) (s : Set ι) : Prop :=
  (∀ i j, -1 ≤ padicValRat 2 (A i j)) ∧
  ∀ j, support A j = ∅ ∨ support A j = s

theorem integral (A : Matrix ι κ ℚ) : Bounded 2 0 A ↔ Fits A ∅ := by
  rw [zero_budget]
  simp only [Fits, or_self, support, Set.eq_empty_iff_forall_notMem, Set.mem_setOf_eq]
  constructor
  · intro h
    exact ⟨fun i j => by specialize h i j; omega, fun j i => by specialize h i j; omega⟩
  rintro ⟨le,ne⟩ i j
  specialize le i j
  specialize ne j i
  omega

theorem one (A : Matrix ι κ ℚ) : Bounded 2 1 A ↔ ∃ s, Fits A s := by
  rw [one_budget]
  constructor
  · rintro ⟨h, pairs⟩
    by_cases empty : ∀ j, support A j = ∅
    · exact ⟨∅, h, fun j => .inl (empty j)⟩
    push Not at empty
    obtain ⟨x,hx⟩ := empty
    obtain ⟨i,hi⟩ := hx
    refine ⟨support A x, h, fun y => or_iff_not_imp_left.mpr fun hy => ?_⟩
    obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr hy
    have cross (k) : i ∈ support A x ∧ k ∈ support A y ↔
        i ∈ support A y ∧ k ∈ support A x :=
      (pair _ _ _ _ (h i x) (h i y) (h k x) (h k y)).mp (pairs i k x y)
    have hyi := ((cross j).mp ⟨hi,hj⟩).1
    ext k
    simpa only [hi, hyi, true_and] using cross k
  rintro ⟨s,h,hs⟩
  refine ⟨h, fun i j x y => (pair _ _ _ _ (h i x) (h i y) (h j x) (h j y)).mpr ?_⟩
  change i ∈ support A x ∧ j ∈ support A y ↔ i ∈ support A y ∧ j ∈ support A x
  rcases hs x with hx|hx <;> rcases hs y with hy|hy <;> simp [hx,hy]

variable {μ ν : Type*} (A : Matrix ι κ ℚ) (B : Matrix μ ν ℚ)

theorem blocks_zero : Bounded 2 0 (fromBlocks A 0 0 B) ↔
    Bounded 2 0 A ∧ Bounded 2 0 B := by
  simp [zero_budget, Sum.forall]

private theorem left_support (j : κ) :
    support (fromBlocks A 0 0 B) (.inl j) = Sum.inl '' support A j := by
  ext (i|i) <;> simp [support]

private theorem right_support (j : ν) :
    support (fromBlocks A 0 0 B) (.inr j) = Sum.inr '' support B j := by
  ext (i|i) <;> simp [support]

/-- Independent blocks spend the one-bit allowance jointly. -/
theorem blocks_one : Bounded 2 1 (fromBlocks A 0 0 B) ↔
    (Bounded 2 0 A ∧ Bounded 2 1 B) ∨ (Bounded 2 1 A ∧ Bounded 2 0 B) := by
  simp only [one, integral, Fits, Sum.forall, left_support, right_support,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, padicValRat.zero, Set.image_eq_empty, or_self]
  constructor
  · rintro ⟨s, ⟨a,b⟩, l,r⟩
    have ha := fun i j => (a i).1 j
    have hb := fun i j => (b i).2 j
    by_cases z : ∀ j, support A j = ∅
    · refine .inl ⟨⟨ha,z⟩, Sum.inr ⁻¹' s, hb, fun j => (r j).imp_right fun h => ?_⟩
      rw [← h, Set.preimage_image_eq _ Sum.inr_injective]
    obtain ⟨j,hj⟩ := not_forall.mp z
    have eq := (l j).resolve_left hj
    refine .inr ⟨⟨Sum.inl ⁻¹' s, ha, fun x => (l x).imp_right fun h => ?_⟩,
      hb, fun y => (r y).elim id fun h => ?_⟩
    · rw [← h, Set.preimage_image_eq _ Sum.inl_injective]
    rw [← eq] at h
    exact Set.eq_empty_iff_forall_notMem.mpr fun i hi => by
      have := h ▸ Set.mem_image_of_mem (@Sum.inr ι μ) hi
      simp at this
  have zero : (-1 : ℤ) ≤ 0 := by decide
  rintro (⟨⟨a,l⟩,s,b,r⟩|⟨⟨s,a,l⟩,b,r⟩)
  · exact ⟨Sum.inr '' s, ⟨fun i => ⟨a i, fun _ => zero⟩, fun i => ⟨fun _ => zero,b i⟩⟩,
      fun j => .inl (l j), fun j => (r j).imp_right (congrArg _)⟩
  exact ⟨Sum.inl '' s, ⟨fun i => ⟨a i, fun _ => zero⟩, fun i => ⟨fun _ => zero,b i⟩⟩,
    fun j => (l j).imp_right (congrArg _), fun j => .inl (r j)⟩

end

end Max.Arithmetic.MinorResidues
