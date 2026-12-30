import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCombine
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOrientation

/-! # Realizing a quotient basis by an actual physical frame

For every i, multiply the squared identity by the product of the
reference factors. The new numerator includes the overlap factor,
which handles the case where i itself is among those references.
The frame uses original sites at a fixed list of different labels.
No distinctness of their positions is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFrame

open HeightApolloniusBinary HeightApolloniusPivot HeightApolloniusCombine
open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusOrientation
open Finset MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} {p : Fin n → Space} {S : Set Space} {u : Fin b → Fin n}
  {W : Submodule (ZMod 2) (Bits n)}

theorem lift (off : ∀ x ∈ S, ∀ i, x ≠ p i) (inj : Function.Injective u)
    (i : Fin n) (T : Finset (Fin b)) (h : Resolved p S d (mark {i} + mark (T.image u))) :
    ∃ P Q : Poly, P.totalDegree ≤ d+2*n ∧ Q.totalDegree ≤ d+2*n ∧
      ∀ x ∈ S, read x Q ≠ 0 ∧
        (read x Q * dist x (p i))^2 = (read x P * ∏ j ∈ T, dist x (p (u j)))^2 := by
  obtain ⟨A,B,ok⟩ := h
  let V := T.image u
  let J := ({i} : Finset (Fin n)) ∩ V
  refine ⟨A*poly p J,B*poly p V,
    (totalDegree_mul ..).trans (Nat.add_le_add ok.num (HeightApolloniusCombine.degree ..)),
    (totalDegree_mul ..).trans (Nat.add_le_add ok.den (HeightApolloniusCombine.degree ..)),?_⟩
  intro x hx
  rw [map_mul,map_mul]
  refine ⟨mul_ne_zero (ok.live x hx) (live (off x hx) _),?_⟩
  have ref : read x (poly p V) = (∏ j ∈ T, dist x (p (u j)))^2 := by
    rw [actual,product,show V = T.image u from rfl,prod_image inj.injOn,prod_pow]
  have eq := shared p x (mark {i}) (mark V)
  rw [HeightApolloniusBinary.read,HeightApolloniusBinary.read,← actual p x V,ref,
    product,prod_singleton] at eq
  rw [ref,mul_pow,mul_pow,mul_pow,mul_pow,ok.holds x hx]
  change _ = _ * (read x (poly p J))^2 * _
  unfold J V at *
  linear_combination (read x B)^2 * (∏ j ∈ T, dist x (p (u j)))^2 * eq

theorem frame (off : ∀ x ∈ S, ∀ i, x ≠ p i) (ref : References W u)
    (laws : ∀ w ∈ W, Resolved p S d w) :
    ∃ F : Frame n b (d+2*n), F.ref = p ∘ u ∧ ∀ y ∈ S, Live F y ∧ Law F p y := by
  choose T useT using ref.lift
  choose P Q smallP smallQ test using fun i => lift off ref.inj i (T i) (laws _ (useT i))
  exact ⟨⟨p ∘ u,T,P,Q,smallP,smallQ⟩,rfl,
    fun y hy => ⟨fun i => (test i y hy).1,fun i => (test i y hy).2⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFrame
