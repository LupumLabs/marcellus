import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTop
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Module.Submodule.Union

/-! # Projection detected by a common factor of translates

A polynomial dividing its own translate is unchanged. The directions
fixing it form a rational vector subspace. A nonconstant polynomial gives
a proper subspace, so distinct values of a suitable linear form yield
relatively prime inverse translates of each common irreducible factor.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFactors

open MvPolynomial SixDegree SixShift

set_option autoImplicit false
noncomputable section

variable {f p : Poly} {a b : Point} {A : Finset Point} {d : ℕ}

def Wide (A : Finset Point) (d : ℕ) : Prop :=
  ∀ c : Point →ₗ[ℚ] ℚ, c ≠ 0 → d < (A.image c).card

theorem positive (hf : Irreducible f) : 0 < f.totalDegree := by
  by_contra! bad
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero bad)
  have hn : coeff 0 f ≠ 0 := C_ne_zero.mp (e ▸ hf.ne_zero : (C (coeff 0 f) : Poly) ≠ 0)
  exact hf.not_isUnit (e.symm ▸ IsUnit.map C (isUnit_iff_ne_zero.mpr hn))

theorem difference (h : shift (-a) f ∣ shift (-b) f) : shift (a - b) f = f := by
  have e := map_dvd (shift a) h
  rw [shift_add, shift_add, add_neg_cancel, shift_zero, ← sub_eq_add_neg] at e
  by_contra ne
  have dvd := dvd_sub e (dvd_refl f)
  have deg := totalDegree_le_of_dvd_of_isDomain dvd (sub_ne_zero.mpr ne)
  exact deg.not_gt ((SixTop.translation (a - b) f).diff.resolve_left (sub_ne_zero.mpr ne))

def line (x a : Point) : Poly →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (a i)

theorem eval_line (x a : Point) (t : ℚ) (f : Poly) :
    Polynomial.eval t (line x a f) = eval (x + t • a) f := by
  have e : (Polynomial.evalRingHom t).comp (line x a) = eval (x + t • a) := by
    apply ringHom_ext
    · intro c
      simp [line]
    intro i
    simp [line]; exact mul_comm _ _
  exact DFunLike.congr_fun e f

theorem along (h : shift a f = f) (t : ℚ) : shift (t • a) f = f := by
  apply MvPolynomial.funext
  intro x
  have nat (n : ℕ) : eval (x + n • a) f = eval x f := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, ← eval_shift, h, ih]
  have e : line x a f = Polynomial.C (eval x f) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨n, rfl⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [eval_line, Polynomial.eval_C, Nat.cast_smul_eq_nsmul, nat]
  rw [eval_shift, ← eval_line, e, Polynomial.eval_C]

def stabilizer (f : Poly) : Submodule ℚ Point where
  carrier := {a | shift a f = f}
  zero_mem' := shift_zero f
  add_mem' {a b} ha hb := by
    change shift (a + b) f = f
    rw [← shift_add, show shift b f = f from hb]
    exact ha
  smul_mem' t _ h := along h t

theorem detects (hf : 0 < f.totalDegree) :
    ∃ c : Point →ₗ[ℚ] ℚ, c ≠ 0 ∧ ∀ a, shift a f = f → c a = 0 := by
  have small : stabilizer f < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have eq : f = C (eval 0 f) := by
      apply MvPolynomial.funext
      intro x
      have fix : shift x f = f :=
        show x ∈ stabilizer f by rw [e]; exact Submodule.mem_top
      rw [eval_C, ← zero_add x, ← eval_shift, fix]
    rw [eq, totalDegree_C] at hf
    exact lt_irrefl _ hf
  obtain ⟨c, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ small
  exact ⟨c, ne, fun _ h => le h⟩

theorem product_lower {ι : Type*} (q : ι → Poly) (irr : ∀ i, Irreducible (q i))
    (s : Finset ι) : s.card ≤ (∏ i ∈ s, q i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have nz : ∏ j ∈ s, q j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (irr j).ne_zero
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
      totalDegree_mul_of_isDomain (irr i).ne_zero nz]
    have := positive (irr i)
    omega

theorem escape (hp : p ≠ 0) (wide : Wide A p.totalDegree) (hf : Irreducible f) :
    ∃ a ∈ A, ¬ f ∣ shift a p := by
  by_contra! bad
  obtain ⟨c, hc, test⟩ := detects (positive hf)
  let I := A.image c
  have hs (i : I) : ∃ a ∈ A, c a = i := Finset.mem_image.mp i.2
  choose u hu he using hs
  let q (i : I) := shift (-u i) f
  have irr (i : I) : Irreducible (q i) := hf.map (equiv (-u i))
  have divides (i : I) : q i ∣ p := by
    have e := map_dvd (shift (-u i)) (bad _ (hu i))
    rwa [shift_add, neg_add_cancel, shift_zero] at e
  have cop (i j : I) (ne : i ≠ j) : IsRelPrime (q i) (q j) := by
    apply (irr i).isRelPrime_iff_not_dvd.mpr
    intro h
    have g := test _ (difference (a := u i) (b := u j) h)
    rw [map_sub, he, he, sub_eq_zero] at g
    exact ne (Subtype.ext g)
  have dvd : ∏ i, q i ∣ p := Fintype.prod_dvd_of_isRelPrime (fun i j => cop i j) divides
  have le := (product_lower q irr Finset.univ).trans
    (totalDegree_le_of_dvd_of_isDomain dvd hp)
  exact (wide c hc).not_ge (by simpa [I] using le)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFactors
