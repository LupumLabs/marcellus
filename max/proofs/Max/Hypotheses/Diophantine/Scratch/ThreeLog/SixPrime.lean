import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRank
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Minimal primes through the rational common zeros

The ideal of two polynomials has a minimal prime below each common
evaluation ideal. Krull's height theorem bounds its height by two.
Successive substitutions exhibit a chain of length three at every point,
so one affine coordinate through the point escapes that minimal prime.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPrime

open MvPolynomial SixDegree

set_option autoImplicit false
noncomputable section

def equations (f g : Poly) : Ideal Poly := Ideal.span {f, g}

def point (x : Point) : Ideal Poly := RingHom.ker (eval x)

def freeze (x : Point) (n : ℕ) : Poly →+* Poly :=
  eval₂Hom C fun i => if i.val < n then C (x i) else X i

variable {x : Point} {n : ℕ} {f g : Poly} {J : Ideal Poly}

theorem left (f g : Poly) : f ∈ equations f g := Ideal.subset_span (by simp)

theorem right (f g : Poly) : g ∈ equations f g := Ideal.subset_span (by simp)

theorem step (x : Point) (hn : n < 3) :
    RingHom.ker (freeze x n) < RingHom.ker (freeze x (n + 1)) := by
  have eq : (freeze x (n + 1)).comp (freeze x n) = freeze x (n + 1) := by
    apply ringHom_ext
    · intro r
      simp [freeze]
    intro i
    by_cases h : i.val < n
    · simp [freeze, h, h.le]
    simp [freeze, h]
  constructor
  · intro p hp
    change freeze x n p = 0 at hp
    change freeze x (n + 1) p = 0
    conv_lhs => rw [← eq, RingHom.comp_apply, hp, map_zero]
  intro bad
  let i : Fin 3 := ⟨n, hn⟩
  have h : (X i - C (x i) : Poly) ∈ RingHom.ker (freeze x (n + 1)) := by
    simp [RingHom.mem_ker, freeze, i]
  have e : (X i - C (x i) : Poly) = 0 := by
    simpa [RingHom.mem_ker, freeze, i] using bad h
  have z := congrArg (eval (fun _ => x i + 1)) e
  simp at z

theorem high (x : Point) : 3 ≤ (RingHom.ker (freeze x 3)).height := by
  haveI prime (k : ℕ) : (RingHom.ker (freeze x k)).IsPrime := RingHom.ker_isPrime _
  have lo : 0 ≤ (RingHom.ker (freeze x 0)).height := bot_le
  have u := (add_le_add_left lo 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime
    (step x (n := 0) (by decide)))
  have v := (add_le_add_left u 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime
    (step x (n := 1) (by decide)))
  exact (add_le_add_left v 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime
    (step x (n := 2) (by decide)))

theorem low (h : J ∈ (equations f g).minimalPrimes) : J.height ≤ 2 := by
  classical
  have bound : ({f, g} : Finset Poly).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have m : J ∈ (Ideal.span (({f, g} : Finset Poly) : Set Poly)).minimalPrimes := by
    simpa [equations] using h
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset m).trans
    (by exact_mod_cast bound)

theorem escapes (h : J ∈ (equations f g).minimalPrimes) (x : Point) :
    ∃ i, X i - C (x i) ∉ J := by
  by_contra! bad
  have eq : (Ideal.Quotient.mk J).comp (freeze x 3) = Ideal.Quotient.mk J := by
    apply ringHom_ext
    · intro r
      simp [freeze]
    intro i
    simp only [RingHom.comp_apply, freeze, eval₂Hom_X', if_pos i.isLt]
    exact (Ideal.Quotient.eq.mpr (bad i)).symm
  have le : RingHom.ker (freeze x 3) ≤ J := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← eq, RingHom.comp_apply, hp, map_zero]
  exact (by decide : ¬(3 : ℕ∞) ≤ 2) ((high x).trans ((Ideal.height_mono le).trans (low h)))

theorem cover (hf : eval x f = 0) (hg : eval x g = 0) :
    ∃ J ∈ (equations f g).minimalPrimes, J ≤ point x := by
  haveI : (point x).IsPrime := RingHom.ker_isPrime _
  apply Ideal.exists_minimalPrimes_le
  rw [equations, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  change eval x p = 0
  rcases hp with rfl | rfl
  exacts [hf, hg]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPrime
