import Mhd.Kyp.Hall.Locality.PhysicalBudgetMode

/-!
# Convexity in the polynomial coefficients and the squared rate

A design with strict slack at any budget can be mixed into a weak
optimizer. The result uses the original four degree bounds.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design
noncomputable section

open Mhd.Certificates Polynomial

variable {R : ℕ} {a b t r y : ℝ} {D E : Design R}

private def combinePoly (a b : ℝ) (p q : ℝ[X]) := Polynomial.C a * p + Polynomial.C b * q

private theorem degree (a b : ℝ) (p q : ℝ[X]) :
    (combinePoly a b p q).natDegree ≤ max p.natDegree q.natDegree :=
  (natDegree_add_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))

private theorem mixed (a b : ℝ) {p q : ℝ[X]} (hp : p = 0 ∨ 2*p.natDegree+1 ≤ R)
    (hq : q = 0 ∨ 2*q.natDegree+1 ≤ R) :
    combinePoly a b p q = 0 ∨ 2*(combinePoly a b p q).natDegree+1 ≤ R := by
  by_cases h : R = 0
  · simp [combinePoly,hp.resolve_right (by omega),hq.resolve_right (by omega)]
  right
  have := degree a b p q
  have bound (f : ℝ[X]) (hf : f = 0 ∨ 2*f.natDegree+1 ≤ R) : 2*f.natDegree+1 ≤ R := by
    rcases hf with rfl|h₁
    · rw [natDegree_zero]; omega
    exact h₁
  have := bound p hp
  have := bound q hq
  omega

def combine (a b : ℝ) (D E : Design R) : Design R :=
  ⟨combinePoly a b D.u E.u,combinePoly a b D.p E.p,combinePoly a b D.w E.w,
    combinePoly a b D.v E.v,mixed a b D.hu E.hu,
    by have := degree a b D.p E.p; have := D.hp; have := E.hp; omega,
    by have := degree a b D.w E.w; have := D.hw; have := E.hw; omega,
    mixed a b D.hv E.hv⟩

theorem scale_block {l : ℝ} (hl : 0 < l) (D : Design R) (s : ℝ) :
    (combine l 0 D D).block l⁻¹ s = D.block 1 s := by
  simp [block,combine,combinePoly,← mul_assoc,hl.ne',mul_left_comm s l]

private theorem mixed_lift {A B C : RankOneBudget} {u : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (hA : A.Covered t) (hB : B.Interior r)
    (h : ∀ x y z, C.lift u x y z = a*A.lift t x y z + b*B.lift r x y z +
      (u-(a*t+b*r))*z^2) (hle : a*t+b*r ≤ u) : C.Interior u := by
  rw [RankOneBudget.interior_iff_lift _ hu]
  intro x y z hn
  rw [h]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (mul_nonneg ha ((A.covered_iff_lift ht).mp hA x y z))
    (mul_pos hb ((B.interior_iff_lift hr).mp hB x y z hn)))
    (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg z))

theorem mix {u : ℝ} (hb : 0 < b) (h₁ : b ≤ 1) (ht : 0 < t) (hr : 0 < r)
    (hu : 0 < u) (hle : (1-b)*t+b*r ≤ u) (hD : D.Covers t y) (hE : E.Beats r y) :
    (combine (1-b) b D E).Beats u y := by
  constructor
  · refine mixed_lift (sub_nonneg.mpr h₁) hb ht hr hu hD.1 hE.1 ?_ hle
    intro x v z
    simp [first,combine,combinePoly,RankOneBudget.lift]
    ring
  refine mixed_lift (sub_nonneg.mpr h₁) hb ht hr hu hD.2 hE.2 ?_ hle
  intro x v z
  simp [second,combine,combinePoly,RankOneBudget.lift]
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Design
