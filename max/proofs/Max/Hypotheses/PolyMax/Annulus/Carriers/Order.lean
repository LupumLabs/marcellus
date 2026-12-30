import Max.Hypotheses.PolyMax.Annulus.Carriers.Clear
import Max.Hypotheses.PolyMax.Annulus.Carriers.Marks
import Max.Hypotheses.PolyMax.Annulus.Variation

/-! # A common low-crossing order for sites on rational curves -/

namespace Max.Hypotheses.PolyMax.Annulus.Carriers

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Polynomial

variable {n r d : ℕ} {p : Fin n → Space}

/-- A cover of the sites, without any restriction on the observation point.
Parameters are real and only the denominators at the chosen parameters matter. -/
def Covered (p : Fin n → Space) (r d : ℕ) : Prop :=
  ∃ (a : Fin r → Curve.Coordinates) (b : Fin r → ℝ[X]),
    (∀ i j, (a i j).natDegree ≤ d) ∧ (∀ i, (b i).natDegree ≤ d) ∧
      ∀ i, ∃ l t, (b l).eval t ≠ 0 ∧ p i = Curve.rational (a l) (b l) t

theorem Covered.ordered (h : Covered p r d) :
    ∃ e, Ordered p e (r * (4*d+1)) := by
  obtain ⟨a,b,ha,hb,onCurve⟩ := h
  choose j t ne eq using onCurve
  let f (i : Fin n) := key (j i) (t i)
  let e := Tuple.sort f
  refine ⟨e,?_⟩
  intro s hs
  obtain ⟨Q,deg,nz,sign⟩ := Cuts.test p s hs
  choose P low ev using fun l => pullback (ha l) (hb l) deg
  have order : Monotone (fun i => key ((j ∘ e) i) ((t ∘ e) i)) := Tuple.monotone_sort f
  have value (i) : (P (j i)).eval (t i) =
      ((b (j i)).eval (t i)) ^ 4 * MvPolynomial.eval (fun l => p i l) Q := by
    rw [eq i]
    exact ev _ _ (ne i)
  refine changes order low ?_ ?_
  · intro i
    simpa only [Function.comp_apply,value] using mul_ne_zero (pow_ne_zero 4 (ne (e i))) (nz (e i))
  intro i
  have pos : 0 < ((b (j (e i))).eval (t (e i))) ^ 4 :=
    Even.pow_pos (by decide) (ne (e i))
  simp only [Set.mem_preimage,Function.comp_apply,sign,value,mul_pos_iff_of_pos_left pos]

end
end Max.Hypotheses.PolyMax.Annulus.Carriers
