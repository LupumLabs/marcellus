import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite evidence for equality under every word of whole tables. -/

namespace Navier.ObservationCertificates.AdaptiveVariance

open Module

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The first table acts first, including when the suffix is a certificate word. -/
def wordTest (advance : A → V →ₗ[K] V) (terminal : Dual K V) (word : List A) : Dual K V :=
  word.foldr (fun a suffix => suffix.comp (advance a)) terminal

def wordSpan (advance : A → V →ₗ[K] V) (terminal : Dual K V) : Submodule K (Dual K V) :=
  Submodule.span K (Set.range (wordTest advance terminal))

private theorem wordSpan_le_of_closed {advance : A → V →ₗ[K] V} {terminal : Dual K V}
    {space : Submodule K (Dual K V)} (seed : terminal ∈ space)
    (closed : ∀ a, space ≤ space.comap (advance a).dualMap) :
    wordSpan advance terminal ≤ space := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨word, rfl⟩
  induction word with
  | nil => exact seed
  | cons a word ih => exact closed a ih

private theorem eq_of_mem_span {ι : Type*} {tests : ι → Dual K V} {x y : V}
    (agree : ∀ i, tests i x = tests i y) {f : Dual K V}
    (mem : f ∈ Submodule.span K (Set.range tests)) : f x = f y := by
  have le : Submodule.span K (Set.range tests) ≤ LinearMap.ker (Dual.eval K V (x - y)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simp [LinearMap.mem_ker, agree i]
  simpa [LinearMap.mem_ker, sub_eq_zero] using le mem

/-- Exact coefficient identities against the admitted terminal and whole-table actions.
Each stored test is reconstructed by replaying its word. -/
structure WordCertificate (advance : A → V →ₗ[K] V) (terminal : Dual K V) (n : ℕ) where
  words : Fin n → List A
  seed : Fin n → K
  prepend : A → Fin n → Fin n → K
  seed_eq : terminal = ∑ j, seed j • wordTest advance terminal (words j)
  prepend_eq : ∀ a i, (wordTest advance terminal (words i)).comp (advance a) =
    ∑ j, prepend a i j • wordTest advance terminal (words j)

namespace WordCertificate

variable {advance : A → V →ₗ[K] V} {terminal : Dual K V} {n : ℕ}

theorem span_eq (certificate : WordCertificate advance terminal n) :
    Submodule.span K (Set.range fun i => wordTest advance terminal (certificate.words i)) =
      wordSpan advance terminal := by
  let tests := fun i => wordTest advance terminal (certificate.words i)
  let space := Submodule.span K (Set.range tests)
  have mem (i : Fin n) : tests i ∈ space := Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨certificate.words i, rfl⟩
  · refine wordSpan_le_of_closed (space := space) ?_ ?_
    · rw [certificate.seed_eq]
      exact space.sum_mem fun i _ => space.smul_mem _ (mem i)
    · intro a
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change (tests i).comp (advance a) ∈ space
      rw [certificate.prepend_eq a i]
      exact space.sum_mem fun j _ => space.smul_mem _ (mem j)

/-- The same evidence checks agreement and identifies a legal test on disagreement. -/
theorem agrees_iff (certificate : WordCertificate advance terminal n) (x y : V) :
    (∀ w, wordTest advance terminal w x = wordTest advance terminal w y) ↔
      ∀ i, wordTest advance terminal (certificate.words i) x =
        wordTest advance terminal (certificate.words i) y := by
  refine ⟨fun h i => h (certificate.words i), fun h w => ?_⟩
  apply eq_of_mem_span h
  rw [certificate.span_eq]
  exact Submodule.subset_span ⟨w, rfl⟩

end WordCertificate

section Depth

variable (advance : A → V →ₗ[K] V) (terminal : Dual K V)

private def depthSpace (k : ℕ) : Submodule K (Dual K V) :=
  Submodule.span K {f | ∃ word, word.length ≤ k ∧ wordTest advance terminal word = f}

private theorem depthSpace_mono {k l : ℕ} (hle : k ≤ l) :
    depthSpace advance terminal k ≤ depthSpace advance terminal l :=
  Submodule.span_mono fun _ ⟨w, hw, h⟩ => ⟨w, hw.trans hle, h⟩

private theorem depthSpace_le (k : ℕ) : depthSpace advance terminal k ≤ wordSpan advance terminal :=
  Submodule.span_mono fun _ ⟨w, _, h⟩ => ⟨w, h⟩

private theorem depthSpace_eq_of_stable {k : ℕ}
    (stable : depthSpace advance terminal k = depthSpace advance terminal (k + 1)) :
    depthSpace advance terminal k = wordSpan advance terminal := by
  refine le_antisymm (depthSpace_le advance terminal k) (wordSpan_le_of_closed ?_ ?_)
  · exact Submodule.subset_span ⟨[], Nat.zero_le _, rfl⟩
  · intro a
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    change wordTest advance terminal (a :: w) ∈ depthSpace advance terminal k
    rw [stable]
    exact Submodule.subset_span ⟨a :: w, Nat.succ_le_succ hw, rfl⟩

variable [FiniteDimensional K (Dual K V)]

private theorem depthSpace_full_or_large (hnonzero : terminal ≠ 0) (k : ℕ) :
    depthSpace advance terminal k = wordSpan advance terminal ∨
      k + 1 ≤ finrank K (depthSpace advance terminal k) := by
  induction k with
  | zero =>
    have mem : terminal ∈ depthSpace advance terminal 0 :=
      Submodule.subset_span ⟨[], le_rfl, rfl⟩
    have hpos : 0 < finrank K (depthSpace advance terminal 0) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨(⟨terminal, mem⟩ : depthSpace advance terminal 0),
          fun h => hnonzero (congrArg Subtype.val h)⟩
    exact Or.inr hpos
  | succ k ih =>
    have hle := depthSpace_mono advance terminal (Nat.le_succ k)
    by_cases heq : depthSpace advance terminal (k + 1) = wordSpan advance terminal
    · exact Or.inl heq
    have hlt := lt_of_le_of_ne hle (fun h => heq (h.symm.trans
      (depthSpace_eq_of_stable advance terminal h)))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rcases ih with ih | ih
    · exact (heq (le_antisymm (depthSpace_le advance terminal _) (ih ▸ hle))).elim
    · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt ih hdim))

/-- The observable dimension bounds the length of a legal distinguishing word. -/
theorem exists_shorter_than_finrank_of_distinguishable (x y : V)
    (h : ∃ w, wordTest advance terminal w x ≠ wordTest advance terminal w y) :
    ∃ w, w.length < finrank K (wordSpan advance terminal) ∧
      wordTest advance terminal w x ≠ wordTest advance terminal w y := by
  have hnonzero : terminal ≠ 0 := by
    intro hz
    have all_zero (w : List A) : wordTest advance terminal w = 0 := by
      induction w with
      | nil => exact hz
      | cons a w ih =>
        change (wordTest advance terminal w).comp (advance a) = 0
        simp [ih]
    obtain ⟨w, hw⟩ := h
    exact hw (by rw [all_zero w]; rfl)
  have hseed : terminal ∈ wordSpan advance terminal := Submodule.subset_span ⟨[], rfl⟩
  have hpos : 0 < finrank K (wordSpan advance terminal) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨(⟨terminal, hseed⟩ : wordSpan advance terminal),
        fun hz => hnonzero (congrArg Subtype.val hz)⟩
  let k := finrank K (wordSpan advance terminal) - 1
  have hk : k + 1 = finrank K (wordSpan advance terminal) := Nat.sub_add_cancel hpos
  have hfull : depthSpace advance terminal k = wordSpan advance terminal := by
    rcases depthSpace_full_or_large advance terminal hnonzero k with hf | hf
    · exact hf
    · apply Submodule.eq_of_le_of_finrank_le (depthSpace_le advance terminal k)
      rwa [hk] at hf
  by_contra! hshort
  obtain ⟨w, hw⟩ := h
  apply hw
  have hmem : wordTest advance terminal w ∈ depthSpace advance terminal k := by
    rw [hfull]
    exact Submodule.subset_span ⟨w, rfl⟩
  let tests := fun w : {w : List A // w.length ≤ k} => wordTest advance terminal w.val
  apply eq_of_mem_span (tests := tests)
  · intro u
    exact hshort u.val (hk ▸ Nat.lt_succ_of_le u.property)
  · apply Submodule.span_mono ?_ hmem
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

end Depth

end Navier.ObservationCertificates.AdaptiveVariance
