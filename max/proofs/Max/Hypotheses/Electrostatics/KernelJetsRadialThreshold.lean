import Max.Hypotheses.Electrostatics.KernelJetsRadialSign
import Max.Hypotheses.Electrostatics.KernelJetsRadialMass
import Max.Hypotheses.Electrostatics.KernelJetsRadialOrbit
import Max.Hypotheses.Electrostatics.KernelJetsRadialJets

/-! # A sharp threshold from five contacts

The reference masses use combined mass one. The two longitude parameters
are cosines of four times the angle, so the edge harmonic includes (1-s)².
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile

open JetControl Cubic RadialOrbit
set_option autoImplicit false
noncomputable section

structure FiveContacts (r s : ℝ) where
  profile : OcticProfile
  masses : ContactMasses
  x : ℝ
  y : ℝ
  u : ℝ
  w : ℝ
  radius : 0 < r ∧ r ≤ 1
  height : y ≤ 1 ∧ s ≤ 1
  equator : -1 ≤ u ∧ u ≤ 1
  edge : -1 ≤ w ∧ w ≤ 1
  weights : 0 ≤ masses.first ∧ 0 ≤ masses.second ∧ 0 ≤ masses.equator ∧
    0 < masses.edge ∧ 0 ≤ masses.pole
  mass : masses.total = 1
  balanced : masses.Balanced (r^2) s x y u ((1-s)^2*w)
  outer : profile.OuterSign s x y u
  inner : profile.InnerSign (r^2) s ((1-s)^2*w)
  rank : (contactMatrix (r^2) s x y u ((1-s)^2*w)).det ≠ 0

namespace FiveContacts

variable {r s t : ℝ}

theorem threshold (h : FiveContacts r s) : SupportedRule r t ↔ s ≤ t := by
  constructor
  · exact fun rule => le_of_not_gt fun below =>
      Contacts.exclude (contacts_of_sign h.outer h.inner) h.rank h.balanced
        h.weights.2.2.2.1 below rule
  intro ht
  let X : Fin 3 → RadialOrbit :=
    ![⟨h.x,1,h.masses.first⟩, ⟨h.y,1,h.masses.second⟩, ⟨0,h.u,h.masses.equator⟩]
  let Y : Fin 2 → RadialOrbit := ![⟨s,h.w,h.masses.edge⟩, ⟨1,1,h.masses.pole⟩]
  obtain ⟨a,b,c,d,e⟩ := h.weights
  have hx := h.outer.pos
  have hy := hx.trans h.outer.order
  have hs := hx.trans h.outer.belt
  have y₁ := h.height.1
  have x₁ := h.outer.order.le.trans y₁
  have s₁ := h.height.2
  refine supported_rule X Y h.radius ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> norm_num [X, valid, hx.le, hy.le, x₁, y₁, h.equator.1, h.equator.2, a, b, c]
  · intro i
    fin_cases i <;> norm_num [Y, valid, hs.le, s₁, h.edge.1, h.edge.2, d.le, e]
  · intro i
    fin_cases i <;> simp [X, hs.le.trans ht]
  · intro i
    fin_cases i <;> simp [Y, ht]
  · simpa [X, Y, Fin.sum_univ_succ, ContactMasses.total, ContactMasses.inner, add_assoc]
      using h.mass
  · intro l
    have row := h.balanced ⟨l,0,0,0,0,0,0,0⟩
    simp [value, symFour, symSix, symEight, RadialOrbit.balance, RadialOrbit.moment,
      X, Y, Fin.sum_univ_succ] at row ⊢
    linear_combination row
  · intro l m
    have row := h.balanced ⟨0,l,m,0,0,0,0,0⟩
    simp [value, symSix, symEight, RadialOrbit.balance, RadialOrbit.moment,
      RadialOrbit.horizontal, X, Y, Fin.sum_univ_succ] at row ⊢
    linear_combination row
  · intro l m
    have row := h.balanced ⟨0,0,0,l,m,0,0,0⟩
    simp [value, symFour, symEight, RadialOrbit.balance, RadialOrbit.moment,
      RadialOrbit.horizontal, X, Y, Fin.sum_univ_succ] at row ⊢
    linear_combination row
  · intro l m n
    have row := h.balanced ⟨0,0,0,0,0,l,m,n⟩
    simp [value, symFour, symSix, symEight, RadialOrbit.balance, RadialOrbit.moment,
      RadialOrbit.horizontal, X, Y, Fin.sum_univ_succ] at row ⊢
    linear_combination row

theorem missedJets_iff (h : FiveContacts r s) : MissedJets r t ↔ s ≤ t :=
  supportedRule_iff_missedJets.symm.trans h.threshold

end FiveContacts
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile
