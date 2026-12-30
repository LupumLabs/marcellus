import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCut
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Rational translations of the trivariate components

A translation preserves prime height. Consequently different translates
of one minimal prime over the two equations are incomparable. They need
not themselves be minimal primes over those same equations.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixShift

open MvPolynomial SixDegree SixPrime

set_option autoImplicit false
noncomputable section

variable {f g : Poly} {x a b : Point} {J : Ideal Poly}

def shift (a : Point) : Poly →+* Poly := eval₂Hom C fun i => X i + C (a i)

theorem shift_C (a : Point) (r : ℚ) : shift a (C r) = C r := by simp [shift]

theorem shift_X (a : Point) (i : Fin 3) : shift a (X i) = X i + C (a i) := by simp [shift]

theorem eval_shift (x a : Point) (f : Poly) : eval x (shift a f) = eval (x + a) f := by
  have eq : (eval x).comp (shift a) = eval (x + a) := by
    apply ringHom_ext
    · intro r
      simp [shift_C]
    intro i
    simp [shift_X]
  exact DFunLike.congr_fun eq f

theorem shift_zero (f : Poly) : shift 0 f = f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_shift, add_zero]

theorem shift_add (a b : Point) (f : Poly) : shift a (shift b f) = shift (a + b) f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_shift, eval_shift, eval_shift, add_assoc]

def equiv (a : Point) : Poly ≃+* Poly where
  __ := shift a
  toFun := shift a
  invFun := shift (-a)
  left_inv f := by rw [shift_add, neg_add_cancel, shift_zero]
  right_inv f := by rw [shift_add, add_neg_cancel, shift_zero]

def moved (a : Point) (J : Ideal Poly) : Ideal Poly := Ideal.comap (equiv a) J

theorem mem : f ∈ moved a J ↔ shift a f ∈ J := Iff.rfl

theorem zero (J : Ideal Poly) : moved 0 J = J :=
  SetLike.ext fun p => by rw [mem, shift_zero]

theorem add (a b : Point) (J : Ideal Poly) : moved b (moved a J) = moved (a + b) J :=
  SetLike.ext fun p => by rw [mem, mem, shift_add, mem]

theorem difference (h : moved a J = moved b J) : moved (a - b) J = J := by
  rw [sub_eq_add_neg, ← add, h, add, add_neg_cancel, zero]

theorem height (a : Point) (J : Ideal Poly) : (moved a J).height = J.height :=
  RingEquiv.height_comap (equiv a) J

theorem prime (a : Point) (h : J.IsPrime) : (moved a J).IsPrime := by
  letI := h
  exact Ideal.IsPrime.comap (equiv a)

theorem through (a : Point) (h : J ≤ point x) : moved a J ≤ point (x + a) := by
  intro p hp
  change eval (x + a) p = 0
  rw [← eval_shift]
  exact h (mem.mp hp)

theorem antichain (h : J ∈ (equations f g).minimalPrimes)
    (le : moved a J ≤ moved b J) : moved a J = moved b J := by
  letI := prime a h.isPrime
  have small : (moved a J).height ≤ 2 := by rw [height]; exact low h
  letI : (moved a J).FiniteHeight := ⟨Or.inr (small.trans_lt (by decide : (2 : ℕ∞) < ⊤)).ne⟩
  exact Ideal.eq_of_le_of_height_le _ le (by rw [height, height])

theorem transverse (h : J ∈ (equations f g).minimalPrimes) (x a : Point) :
    ∃ i, X i - C ((x + a) i) ∉ moved a J := by
  obtain ⟨i, hi⟩ := escapes h x
  refine ⟨i, ?_⟩
  rw [mem, map_sub, shift_X, shift_C, Pi.add_apply, map_add, add_sub_add_right_eq_sub]
  exact hi

theorem include_both (hf : shift a f ∈ J) (hg : shift a g ∈ J) :
    equations f g ≤ moved a J := by
  rw [equations, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  exacts [hf, hg]

open scoped Classical in
/-- Distinct translated components counted without choosing a transverse slice. -/
theorem orbit {s : Finset Point} (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (h : J ∈ (equations f g).minimalPrimes) (hx : J ≤ point x)
    (all : ∀ a ∈ s, shift a f ∈ J ∧ shift a g ∈ J) :
    (s.image fun a => moved a J).card ≤ f.totalDegree * g.totalDegree := by
  let t := s.image fun a => moved a J
  have get (i : t) : ∃ a ∈ s, moved a J = i.val := Finset.mem_image.mp i.2
  choose a ha he using get
  have split (i j : t) (le : moved (a i) J ≤ moved (a j) J) : i = j := by
    apply Subtype.ext
    exact (he i).symm.trans ((antichain h le).trans (he j))
  have bound := SixCut.components hf hg cop (fun i => prime (a i) h.isPrime)
    (fun i => include_both (all _ (ha i)).1 (all _ (ha i)).2) split
    (fun i => through (a i) hx) (fun i => transverse h x (a i))
  simpa only [Fintype.card_coe] using bound

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixShift
