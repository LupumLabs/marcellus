import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!. A pencil whose two lists of columns are the successive iterates of
two vectors under a common shift. The index calculation needs only the two
binary ranks and, in the tie case, the dimension of their sum. -/

namespace Max.Arithmetic.DyadicPencil

open Module Submodule
open scoped TensorProduct

set_option autoImplicit false

noncomputable section

section Orbit

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  (s : End K E) (v : E) {n : ℕ}

/-- Column space in forward difference coordinates. -/
def orbit : Submodule K E := span K (Set.range fun i : ℕ => (s ^ i) v)

/-- The ordinary rank of a column orbit. -/
def length : ℕ := finrank K (orbit s v)

/-- Only the specific column needs to be killed by a power of the shift. -/
def Dies : Prop := ∃ i : ℕ, (s ^ i) v = 0

theorem pow_mem (i : ℕ) : (s ^ i) v ∈ orbit s v :=
  subset_span (Set.mem_range_self i)

theorem self_mem : v ∈ orbit s v := by simpa using pow_mem s v 0

theorem orbit_le {P : Submodule K E} : orbit s v ≤ P ↔ ∀ i : ℕ, (s ^ i) v ∈ P :=
  span_le.trans Set.range_subset_iff

theorem pow_mem_orbit {x : E} (hx : x ∈ orbit s v) (i : ℕ) : (s ^ i) x ∈ orbit s v := by
  suffices orbit s v ≤ (orbit s v).comap (s ^ i) from this hx
  rw [orbit_le]
  intro j
  simpa only [mem_comap, pow_add, End.mul_apply] using pow_mem s v (i + j)

theorem kill_orbit (h : (s ^ n) v = 0) {x : E} (hx : x ∈ orbit s v) : (s ^ n) x = 0 := by
  suffices orbit s v ≤ LinearMap.ker (s ^ n) from this hx
  rw [orbit_le]
  intro j
  rw [LinearMap.mem_ker, ← End.mul_apply, ← pow_add, add_comm, pow_add, End.mul_apply, h, map_zero]

private theorem split_orbit : orbit s v = orbit s (s v) ⊔ K ∙ v := by
  apply le_antisymm
  · rw [orbit_le]
    rintro (_ | i)
    · simpa using (show v ∈ orbit s (s v) ⊔ K ∙ v from
        le_sup_right (α := Submodule K E) (mem_span_singleton_self v))
    · rw [pow_succ, End.mul_apply]
      exact (show orbit s (s v) ≤ orbit s (s v) ⊔ K ∙ v from le_sup_left) (pow_mem _ _ _)
  · rw [sup_le_iff, orbit_le, span_singleton_le_iff_mem]
    exact ⟨fun i => by simpa only [pow_succ, End.mul_apply] using pow_mem s v (i+1), self_mem _ _⟩

private theorem orbit_zero : orbit s 0 = ⊥ := by
  rw [← le_bot_iff, orbit_le]
  simp

private theorem finite_orbit_aux (h : (s ^ n) v = 0) : FiniteDimensional K (orbit s v) := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, End.one_apply] at h
    rw [h, orbit_zero]
    infer_instance
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at h
    have := ih _ h
    rw [split_orbit]
    infer_instance

theorem finite_orbit (h : Dies s v) : FiniteDimensional K (orbit s v) := by
  obtain ⟨_, h⟩ := h
  exact finite_orbit_aux _ _ h

private theorem next_length (hv : v ≠ 0) (h : (s ^ n) v = 0) :
    length s v = length s (s v) + 1 := by
  induction n with
  | zero => simp [hv] at h
  | succ n ih =>
    by_cases hn : (s ^ n) v = 0
    · exact ih hn
    rw [pow_succ, End.mul_apply] at h
    have := finite_orbit_aux _ _ h
    have hd := disjoint_span_singleton_of_notMem
      (show v ∉ orbit s (s v) from fun hm => hn (kill_orbit _ _ h hm))
    have ht := finrank_sup_add_finrank_inf_eq (orbit s (s v)) (K ∙ v)
    rwa [← split_orbit, hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv] at ht

/-- The dimension counts exactly the nonzero iterates. -/
theorem length_le_iff (h : Dies s v) (j : ℕ) : length s v ≤ j ↔ (s ^ j) v = 0 := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing v j with
  | zero =>
    simp only [pow_zero, End.one_apply] at hn
    subst v; unfold length; rw [orbit_zero]; simp
  | succ n ih =>
    by_cases hv : v = 0
    · subst v; unfold length; rw [orbit_zero]; simp
    rw [next_length _ _ hv hn]
    rw [pow_succ, End.mul_apply] at hn
    cases j with
    | zero => simp [hv]
    | succ j => rw [Nat.succ_le_succ_iff, pow_succ, End.mul_apply, ih _ _ hn]

theorem dies_at (h : Dies s v) : (s ^ length s v) v = 0 :=
  (length_le_iff _ _ h _).mp le_rfl

theorem dies_add {w : E} (hv : Dies s v) (hw : Dies s w) :
    (s ^ max (length s v) (length s w)) (v + w) = 0 := by
  rw [map_add, (length_le_iff _ _ hv _).mp (le_max_left _ _),
    (length_le_iff _ _ hw _).mp (le_max_right _ _), add_zero]

/-- Taking forward differences does not change the column space. -/
theorem orbit_columns (f : ℕ → E) (hf : ∀ i, s (f i) = f (i+1) - f i) :
    orbit s (f 0) = span K (Set.range f) := by
  let P := span K (Set.range f)
  have hm (i : ℕ) : f i ∈ P := subset_span (Set.mem_range_self _)
  have hs : P ≤ P.comap s := by
    rw [show P = span K (Set.range f) from rfl, span_le, Set.range_subset_iff]
    intro i
    rw [SetLike.mem_coe, mem_comap, hf]
    exact P.sub_mem (hm _) (hm _)
  apply le_antisymm
  · rw [orbit_le]
    intro i
    induction i with
    | zero => simpa using hm 0
    | succ i ih =>
      rw [pow_succ', End.mul_apply]
      exact hs ih
  · rw [span_le, Set.range_subset_iff]
    simp only [SetLike.mem_coe]
    intro i
    induction i with
    | zero => exact self_mem _ _
    | succ i ih =>
      have hx := pow_mem_orbit s (f 0) ih 1
      rw [pow_one, hf] at hx
      simpa only [sub_add_cancel] using (orbit s (f 0)).add_mem hx ih

end Orbit

abbrev Binary := ZMod 2

section Binary

variable {E : Type*} [AddCommGroup E] [Module Binary E] (s : End Binary E) (a b : E)

private theorem dichotomy : ∀ c : Binary, c = 0 ∨ c = 1 := by decide

private theorem twice (x : E) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : Binary => c • x) (show (1 : Binary) + 1 = 0 by decide)

/-- The unique nonzero vector killed by the shift in a nonzero cyclic space. -/
private theorem last_unique {n : ℕ} {x : E} (hx : x ∈ orbit s a) (hx₀ : x ≠ 0)
    (hs : s x = 0) (ha : (s ^ (n + 1)) a = 0) (ha' : (s ^ n) a ≠ 0) :
    x = (s ^ n) a := by
  induction n generalizing a with
  | zero =>
    rw [pow_one] at ha
    rw [split_orbit, ha, orbit_zero, bot_sup_eq, mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rcases dichotomy c with rfl | rfl
    · simp at hx₀
    · simp
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at ha
    suffices h : x ∈ orbit s (s a) by
      rw [pow_succ, End.mul_apply] at ha' ⊢
      exact ih _ h ha ha'
    rw [split_orbit, mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
    rcases dichotomy c with rfl | rfl
    · simpa using hu
    · have h : (s ^ (n + 1)) (u + (1 : Binary) • a) = 0 := by
        rw [pow_succ, End.mul_apply, hs, map_zero]
      rw [one_smul, map_add, kill_orbit _ _ ha hu, zero_add] at h
      exact (ha' h).elim

private theorem common_last {n : ℕ} (ha : (s ^ (n + 1)) a = 0) (ha' : (s ^ n) a ≠ 0)
    (hb : (s ^ (n + 1)) b = 0) (hb' : (s ^ n) b ≠ 0) :
    Disjoint (orbit s a) (orbit s b) ↔ (s ^ n) a ≠ (s ^ n) b := by
  rw [Submodule.disjoint_def]
  constructor
  · intro hd he
    exact ha' (hd _ (pow_mem _ _ n) (he.symm ▸ pow_mem s b n))
  · intro h x hx hy
    by_contra hx₀
    have hd : Dies s x := ⟨_, kill_orbit _ _ ha hx⟩
    obtain ⟨i, hi⟩ : ∃ i, length s x = i + 1 := by
      have : ¬length s x ≤ 0 := by simpa [length_le_iff _ _ hd] using hx₀
      exact ⟨length s x - 1, by omega⟩
    have hn : (s ^ i) x ≠ 0 := mt (length_le_iff _ _ hd _).mpr (by omega)
    have hz : s ((s ^ i) x) = 0 := by
      rw [← End.mul_apply, ← pow_succ', ← hi, dies_at _ _ hd]
    exact h ((last_unique s a (pow_mem_orbit _ _ hx i) hn hz ha ha').symm.trans
      (last_unique s b (pow_mem_orbit _ _ hy i) hn hz hb hb'))

/-- If the columns have the same positive length, a drop at one is equivalent
to a nonzero intersection. The zero-length case also satisfies the equivalence. -/
theorem tie_iff (ha : Dies s a) (hb : Dies s b) (he : length s a = length s b) :
    length s (a + b) = length s a ↔ Disjoint (orbit s a) (orbit s b) := by
  have hd : Dies s (a + b) := ⟨_, dies_add _ _ ha hb⟩
  have hl := (length_le_iff _ _ hd _).mpr (dies_add _ _ ha hb)
  rw [← he, max_self] at hl
  cases hp : length s a with
  | zero =>
    have := (length_le_iff _ _ ha 0).mp (le_of_eq hp)
    simp only [pow_zero, End.one_apply] at this
    rw [show length s (a + b) = 0 by omega, this, orbit_zero]
    simp
  | succ n =>
    have hn : (s ^ n) a ≠ 0 := mt (length_le_iff _ _ ha _).mpr (by omega)
    have hn' : (s ^ n) b ≠ 0 := mt (length_le_iff _ _ hb _).mpr (by omega)
    rw [common_last _ _ _ ((length_le_iff _ _ ha _).mp (le_of_eq hp)) hn
      ((length_le_iff _ _ hb _).mp (by omega)) hn',
      show length s (a + b) = n + 1 ↔ ¬length s (a + b) ≤ n by omega,
      length_le_iff _ _ hd, map_add]
    exact not_congr ⟨fun h => add_right_cancel (h.trans (twice _).symm),
      fun h => by rw [h, twice]⟩

/-- The dimension of the common binary quotient when the columns generate it. -/
def dimension : ℕ := finrank Binary (orbit s a ⊔ orbit s b : Submodule Binary E)

theorem dimension_eq_iff (ha : Dies s a) (hb : Dies s b) :
    dimension s a b = length s a + length s b ↔ Disjoint (orbit s a) (orbit s b) := by
  have := finite_orbit _ _ ha
  have := finite_orbit _ _ hb
  unfold dimension length
  rw [← finrank_sup_add_finrank_inf_eq, left_eq_add, Submodule.finrank_eq_zero,
    disjoint_iff_inf_le, le_bot_iff]

/-- At least one of the two binary specializations has full generic rank. -/
theorem endpoint_max (ha : Dies s a) (hb : Dies s b) :
    max (length s a) (length s (a + b)) = max (length s a) (length s b) := by
  have hd : Dies s (a + b) := ⟨_, dies_add _ _ ha hb⟩
  have hl := (length_le_iff _ _ hd _).mpr (dies_add _ _ ha hb)
  have hu := dies_add _ _ ha hd
  rw [← add_assoc, twice, zero_add, ← length_le_iff _ _ hb] at hu
  omega

theorem dominant (ha : Dies s a) (hb : Dies s b) (h : length s b < length s a) :
    length s (a + b) = length s a := by
  have := endpoint_max s b a hb ha
  rw [add_comm b] at this
  omega

/-- The exact test for equality of simplified and coupled ranks. -/
theorem endpoint_eq_iff (ha : Dies s a) (hb : Dies s b) :
    length s a = length s (a + b) ↔
      length s b ≤ length s a ∧
        (length s a = length s b → 0 < length s a → dimension s a b = 2 * length s a) := by
  have hm := endpoint_max _ _ _ ha hb
  by_cases he : length s a = length s b
  · have ht := (tie_iff _ _ _ ha hb he).trans (dimension_eq_iff _ _ _ ha hb).symm
    omega
  · by_cases h : length s b < length s a
    · have := dominant _ _ _ ha hb h
      omega
    · omega

theorem max_le_dimension (ha : Dies s a) (hb : Dies s b) :
    max (length s a) (length s b) ≤ dimension s a b := by
  have := finite_orbit _ _ ha
  have := finite_orbit _ _ hb
  exact max_le (Submodule.finrank_mono le_sup_left) (Submodule.finrank_mono le_sup_right)

end Binary

section Extension

variable {E K : Type*} [AddCommGroup E] [Module Binary E] [Field K] [Algebra Binary K]
  (s : End Binary E) (a b : E) (t : K)

/-- Specialization after scalar extension. In particular one can use the
indeterminate over the rational function field. -/
def pencilRank : ℕ :=
  length (s.baseChange K) ((1 : K) ⊗ₜ[Binary] a + t ⊗ₜ[Binary] b)

private theorem no_cancel (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    (1 : K) ⊗ₜ[Binary] a + t ⊗ₜ[Binary] b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ev (f : Module.Dual Binary E) : f a • (1 : K) + f b • t = 0 := by
      have hv := congrArg (fun x => TensorProduct.rid Binary K (f.baseChange K x)) h
      simpa only [map_add, LinearMap.baseChange_tmul, TensorProduct.rid_tmul, map_zero] using hv
    have hb : b = 0 := by
      by_contra hn
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one Binary hn
      have hv := ev f
      rcases dichotomy (f a) with ha | ha
      · simp [ha, hf, ht₀] at hv
      · rw [ha, hf, one_smul, one_smul] at hv
        have hu : (1 : K) + 1 = 0 := by
          simpa using congrArg (algebraMap Binary K) (show (1 : Binary) + 1 = 0 by decide)
        exact ht₁ (add_left_cancel (hv.trans hu.symm))
    refine ⟨?_, hb⟩
    by_contra hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one Binary hn
    simpa [hb, hf] using ev f
  · rintro ⟨rfl, rfl⟩
    simp

/-- Every parameter outside the prime field attains the generic rank,
even in the smallest proper extension. No polynomial elimination is needed. -/
theorem generic_rank (ha : Dies s a) (hb : Dies s b) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    pencilRank s a b t = max (length s a) (length s b) := by
  let v := (1 : K) ⊗ₜ[Binary] a + t ⊗ₜ[Binary] b
  have hh (j : ℕ) :
      ((s.baseChange K) ^ j) v = 0 ↔ max (length s a) (length s b) ≤ j := by
    unfold v
    rw [← LinearMap.baseChange_pow, map_add, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, no_cancel _ _ _ ht₀ ht₁, max_le_iff,
      length_le_iff _ _ ha, length_le_iff _ _ hb]
  have hd : Dies (s.baseChange K) v := ⟨_, (hh _).mpr le_rfl⟩
  exact le_antisymm ((length_le_iff _ _ hd _).mpr ((hh _).mpr le_rfl))
    ((hh _).mp (dies_at _ _ hd))

/-- With the common ambient depth added to each corank, the generic depth
is the minimum of the ordinary depths at the two binary endpoints. -/
theorem minimum_depth (ha : Dies s a) (hb : Dies s b) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
    (ambient : ℕ) :
    ambient + (dimension s a b - pencilRank s a b t) =
      min (ambient + (dimension s a b - length s a))
        (ambient + (dimension s a b - length s (a + b))) := by
  rw [generic_rank _ _ _ _ ha hb ht₀ ht₁, ← endpoint_max _ _ _ ha hb]
  omega

end Extension

end

end Max.Arithmetic.DyadicPencil
