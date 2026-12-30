import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixShift

/-! # Independent coordinates on a prime component in arbitrary dimension

A prime ideal of height at most r in d variables leaves at least d−r
coordinate variables algebraically independent modulo that ideal. To
see this, replace one coordinate by an indeterminate over the quotient.
Unless the prime is zero some replacement strictly lowers its height.
Deleting that coordinate from an independent set loses at most one.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFreedom

open MvPolynomial
open Ideal.Quotient (eq_zero_iff_mem)
open Ideal.Quotient renaming mk → quot

set_option autoImplicit false
noncomputable section

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ
abbrev Point (d : ℕ) := Fin d → ℚ

variable {d r : ℕ} {J : Ideal (Poly d)} {f : Poly d} {i : Fin d}

/-- Give coordinate i a free indeterminate over the quotient. -/
def release (J : Ideal (Poly d)) (i : Fin d) :
    Poly d →+* MvPolynomial (Fin d) (Poly d ⧸ J) :=
  eval₂Hom (C.comp ((quot J).comp C)) fun j => if j = i then X j else C (quot J (X j))

def lower (J : Ideal (Poly d)) (i : Fin d) := RingHom.ker (release J i)

def freeze (x : Point d) (s : Finset (Fin d)) : Poly d →+* Poly d :=
  eval₂Hom C fun j => if j ∈ s then C (x j) else X j

theorem prime (h : J.IsPrime) (i : Fin d) : (lower J i).IsPrime := by
  letI := h
  exact RingHom.ker_isPrime _

theorem le (J : Ideal (Poly d)) (i : Fin d) : lower J i ≤ J := by
  have eq : (eval (fun j => quot J (X j))).comp (release J i) = quot J := by
    apply ringHom_ext
    · intro a
      simp [release]
    intro j
    by_cases e : j = i <;> simp [release, e]
  intro f hf
  change release J i f = 0 at hf
  apply eq_zero_iff_mem.mp
  rw [← eq, RingHom.comp_apply, hf, map_zero]

theorem fixed (hf : f ∈ J) (hi : i ∉ f.vars) : f ∈ lower J i := by
  have eq : release J i f = (C.comp (quot J)) f := by
    refine hom_congr_vars (RingHom.ext fun a => by simp [release]) ?_ rfl
    intro j hj _
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [release, ne]
  change release J i f = 0
  rw [eq, RingHom.comp_apply, eq_zero_iff_mem.mpr hf, map_zero]

theorem replace_one (x : Point d) (hf : f ∈ lower J i) : freeze x {i} f ∈ J := by
  have eq : (quot J).comp (freeze x {i}) =
      (eval (fun j => quot J (C (x j)))).comp (release J i) := by
    apply ringHom_ext
    · intro a
      simp [release, freeze]
    intro j
    by_cases e : j = i <;> simp [release, freeze, e]
  change release J i f = 0 at hf
  apply eq_zero_iff_mem.mp
  change ((quot J).comp (freeze x {i})) f = _
  rw [eq, RingHom.comp_apply, hf, map_zero]

theorem replace_all (x : Point d) (same : ∀ i, lower J i = J) (hf : f ∈ J) :
    ∀ s, freeze x s f ∈ J := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have eq : freeze x ∅ = RingHom.id _ := by
      apply ringHom_ext <;> intro a <;> simp [freeze]
    rw [eq]
    exact hf
  | @insert i s hi ih =>
    have eq : freeze x (insert i s) = (freeze x {i}).comp (freeze x s) := by
      apply ringHom_ext
      · intro a
        simp [freeze]
      intro j
      by_cases e : j = i
      · subst j
        simp [freeze, hi]
      by_cases m : j ∈ s <;> simp [freeze, e, m]
    rw [eq, RingHom.comp_apply]
    exact replace_one x ((same i).symm ▸ ih)

theorem descend (h : J.IsPrime) (nz : J ≠ ⊥) : ∃ i, lower J i < J := by
  letI := h
  by_contra! bad
  have same (i : Fin d) : lower J i = J := (le J i).eq_or_lt.resolve_right (bad i)
  apply nz
  apply le_bot_iff.mp
  intro f hf
  change f = 0
  apply MvPolynomial.funext
  intro x
  have eq : freeze x Finset.univ = C.comp (eval x) := by
    apply ringHom_ext <;> intro a <;> simp [freeze]
  have v := replace_all x same hf Finset.univ
  rw [eq, RingHom.comp_apply] at v
  apply ((quot J).comp C).injective
  rw [map_zero, map_zero]
  exact eq_zero_iff_mem.mpr v

def Free (J : Ideal (Poly d)) (s : Finset (Fin d)) : Prop :=
  ∀ f ∈ J, f.vars ⊆ s → f = 0

theorem erase {s : Finset (Fin d)} (free : Free (lower J i) s) : Free J (s.erase i) := by
  intro f hf sub
  exact free f (fixed hf (fun hi => Finset.notMem_erase i s (sub hi)))
    (sub.trans (Finset.erase_subset _ _))

theorem coordinates (h : J.IsPrime) (height : J.height ≤ r) :
    ∃ s, d ≤ s.card + r ∧ Free J s := by
  letI := h
  induction r generalizing J with
  | zero =>
    have zero : J = ⊥ := by
      by_contra ne
      obtain ⟨i, hi⟩ := descend h ne
      letI := prime h i
      have b := (Ideal.height_add_one_le_of_lt_of_isPrime hi).trans height
      simp at b
    exact ⟨Finset.univ, by simp, fun _ hf _ => by simpa [zero] using hf⟩
  | succ r ih =>
    by_cases zero : J = ⊥
    · exact ⟨Finset.univ, by simp, fun _ hf _ => by simpa [zero] using hf⟩
    obtain ⟨i, hi⟩ := descend h zero
    letI := prime h i
    have b := (Ideal.height_add_one_le_of_lt_of_isPrime hi).trans height
    rw [Nat.cast_succ, ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)] at b
    obtain ⟨s, size, free⟩ := ih (prime h i) b
    refine ⟨s.erase i, ?_, erase free⟩
    by_cases mem : i ∈ s
    · rw [Finset.card_erase_of_mem mem]
      omega
    rw [Finset.erase_eq_of_notMem mem]
    omega

end
/-- Open here. A finite incomparable family of height r primes containing
r common low-degree equations should have controlled cardinality when
every smaller-height prime misses some equation. The coordinate theorem
supplies the lower growth test. To prove the upper bound one can seek r
successive equations avoiding all preceding minimal primes, then use
separating polynomials and cancellation at each stage. -/
def ComponentEstimate : Prop :=
  ∀ d : ℕ, ∃ c : ℕ, ∀ r D : ℕ, 0 < D → r ≤ d →
    ∀ F : Fin r → Poly d, (∀ i, (F i).totalDegree ≤ D) →
    (∀ J : Ideal (Poly d), J.IsPrime → (∀ i, F i ∈ J) → (r : ℕ∞) ≤ J.height) →
    ∀ s : Finset (Ideal (Poly d)),
      (∀ J ∈ s, J.IsPrime ∧ J.height = r ∧ ∀ i, F i ∈ J) →
        s.card ≤ c * D ^ r

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFreedom
