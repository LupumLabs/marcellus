import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Translation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Eliminating a common factor of plane translates

The additive stabilizer of a nonconstant plane polynomial lies in the kernel of
a nonzero rational linear form. A common irreducible factor of all translates would
therefore force at least one nonconstant divisor per distinct projection value.
Their product divides the original polynomial, so the projection has bounded size.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Orbit

open MvPolynomial ThreeLogZeroAndDeterminantHypotheses Filtration Triangle
open Interpolate Translation

set_option autoImplicit false
noncomputable section

variable {f p : Plane} {a b : Point} {A : Finset Point} {d : ℕ}

/-- A rational linear form, represented by its pair of coefficients. -/
def linear (c x : Point) : ℚ := c.1 * x.1 + c.2 * x.2

/-- Every nonzero rational projection takes more than d distinct values. -/
def Wide (A : Finset Point) (d : ℕ) : Prop :=
  ∀ c : Point, c ≠ 0 → d < (A.image (linear c)).card

theorem dependent (hf : 0 < f.totalDegree) (ha : translate2 a f = f)
    (hb : translate2 b f = f) : a.1 * b.2 - a.2 * b.1 = 0 := by
  by_contra hn
  let det := a.1 * b.2 - a.2 * b.1
  have nd : det ≠ 0 := hn
  have e : f = C (atPoint 0 f) := by
    apply ext_eval
    intro x
    let s := (x.1 * b.2 - x.2 * b.1) / det
    let t := (a.1 * x.2 - a.2 * x.1) / det
    have decomp : x = (0 + s • a) + t • b := by
      ext <;> simp only [zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, s, t] <;> field_simp <;> unfold det <;> ring
    rw [decomp, fixed_rat hb, fixed_rat ha]
    exact (eval_C _).symm
  rw [e, totalDegree_C] at hf
  exact lt_irrefl _ hf

/-- The coefficient pair may depend on the polynomial. It does not depend on
the finite set of shifts. -/
theorem detects (hf : 0 < f.totalDegree) :
    ∃ c : Point, c ≠ 0 ∧ ∀ a, translate2 a f = f → linear c a = 0 := by
  by_cases h : ∃ a : Point, a ≠ 0 ∧ translate2 a f = f
  · obtain ⟨a, hn, ha⟩ := h
    refine ⟨(-a.2, a.1), ?_, ?_⟩
    · intro e
      exact hn (Prod.ext (congrArg Prod.snd e) (neg_eq_zero.mp (congrArg Prod.fst e)))
    intro b hb
    change -a.2 * b.1 + a.1 * b.2 = 0
    linarith [dependent hf ha hb]
  refine ⟨(1, 0), by simp, fun a ha => ?_⟩
  have e : a = 0 := by_contra fun hn => h ⟨a, hn, ha⟩
  simp [e, linear]

theorem product_lower {ι : Type*} (Q : ι → Plane) (hQ : ∀ i, Irreducible (Q i))
    (s : Finset ι) : s.card ≤ (∏ i ∈ s, Q i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hz : ∏ j ∈ s, Q j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hQ j).ne_zero
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
      totalDegree_mul_of_isDomain (hQ i).ne_zero hz]
    have := positive_degree (hQ i)
    omega

/-- A common irreducible divisor gives a projection with at most deg p values. -/
theorem narrow (hf : Irreducible f) (hp : p ≠ 0)
    (h : ∀ a ∈ A, f ∣ translate2 a p) :
    ∃ c : Point, c ≠ 0 ∧ (A.image (linear c)).card ≤ p.totalDegree := by
  obtain ⟨c, hc, test⟩ := detects (positive_degree hf)
  let I := A.image (linear c)
  have hs (i : I) : ∃ a ∈ A, linear c a = i := Finset.mem_image.mp i.2
  choose u hu he using hs
  let Q (i : I) := translate2 (-u i) f
  have irr (i : I) : Irreducible (Q i) := Translation.irreducible hf _
  have divides (i : I) : Q i ∣ p := by
    have e := map_dvd (translate2 (-u i)) (h _ (hu i))
    rwa [shift_add, neg_add_cancel, shift_zero] at e
  have cop (i j : I) (hne : i ≠ j) : IsRelPrime (Q i) (Q j) := by
    apply (irr i).isRelPrime_iff_not_dvd.mpr
    intro bad
    have g := test _ (difference (a := u i) (b := u j) hf.ne_zero bad)
    apply hne
    apply Subtype.ext
    rw [← he, ← he]
    simp only [linear, Prod.fst_sub, Prod.snd_sub] at g ⊢
    linarith
  have dvd : ∏ i, Q i ∣ p :=
    Fintype.prod_dvd_of_isRelPrime (fun i j hn => cop i j hn) divides
  have le := (product_lower Q irr Finset.univ).trans
    (totalDegree_le_of_dvd_of_isDomain dvd hp)
  refine ⟨c, hc, ?_⟩
  simpa [I] using le

/-- For each individual factor, some translate is relatively prime to it. -/
theorem escape (hp : p ≠ 0) (hA : Wide A p.totalDegree) (hf : Irreducible f) :
    ∃ a ∈ A, IsRelPrime f (translate2 a p) := by
  by_contra! bad
  obtain ⟨c, hc, h⟩ := narrow hf hp (A := A) fun a ha =>
    (hf.dvd_or_isRelPrime).resolve_right (bad a ha)
  exact (hA c hc).not_ge h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Orbit
