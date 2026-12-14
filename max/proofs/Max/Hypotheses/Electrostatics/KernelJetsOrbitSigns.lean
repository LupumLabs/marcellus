import Max.Hypotheses.Electrostatics.KernelJetsSymmetry

/-! # Orbit signs at prescribed squared coordinates -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

/-- Horizontal harmonic at squared height t, with x² = (1-t)q. -/
def longitude (t q : ℝ) := (1-t)^2 * (1 - 8*q*(1-q))

theorem exists_longitude {t q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ a : UnitNode Ambient, a.val 2 ^ 2 = t ∧ R a.val = longitude t q ∧
      (q = 1 → xy a.val = 0) := by
  let x := Real.sqrt ((1-t)*q)
  let y := Real.sqrt ((1-t)*(1-q))
  have hx : x^2 = (1-t)*q := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ht') hq)
  have hy : y^2 = (1-t)*(1-q) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hq'))
  let a : UnitNode Ambient := ⟨!₂[x,y,Real.sqrt t], by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change x^2 + y^2 + (Real.sqrt t)^2 = 1^2
    rw [hx, hy, Real.sq_sqrt ht]
    ring⟩
  have hz : a.val 2 ^ 2 = t := Real.sq_sqrt ht
  have hr : R a.val = longitude t q := by
    rw [R_apply, hz, show a.val 0 ^ 2 = (1-t)*q from hx,
      show a.val 1 ^ 2 = (1-t)*(1-q) from hy]
    unfold longitude
    ring
  refine ⟨a,hz,hr,fun h => ?_⟩
  change x * y = 0
  simp [y,h]

theorem orbit_positive {g h : Ambient → ℝ} {p f : ℝ → ℝ → ℝ} {s : ℝ}
    (pg : ∀ a : UnitNode Ambient, ∑ i, g (node a i).val = p (a.val 2 ^ 2) (R a.val))
    (ph : ∀ a : UnitNode Ambient, ∑ i, h (node a i).val = f (a.val 2 ^ 2) (R a.val))
    (outer : ∀ a : UnitNode Ambient, xy a.val = 0 ∨ a.val 2 ^ 2 = s → 0 < g a.val + h a.val)
    (t q : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (site : q = 1 ∨ t = s) : 0 < p t (longitude t q) + f t (longitude t q) := by
  obtain ⟨a,hz,hr,mer⟩ := exists_longitude ht ht' hq hq'
  have ha : xy a.val = 0 ∨ a.val 2 ^ 2 = s := by
    rcases site with h | h
    · exact Or.inl (mer h)
    · exact Or.inr (hz.trans h)
  have pos : 0 < ∑ i, (g (node a i).val + h (node a i).val) :=
    Finset.sum_pos (fun i _ => outer _ (support a i ha)) Finset.univ_nonempty
  rwa [Finset.sum_add_distrib, pg, ph, hz, hr] at pos

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
