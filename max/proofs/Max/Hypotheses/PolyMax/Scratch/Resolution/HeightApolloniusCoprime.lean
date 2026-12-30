import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusThin

/-! # Polynomial occupancy under two relatively prime spatial equations

Two nonzero equations of degree at most d give a common bivariate
cutoff D = 2d²+1. The bounds below have polynomial growth in d,
the number n of sites and the number of moving labels. They include
the singular points of the spatial equations, isolated degenerate
field zeros and ordinary folds on wholly polar components. Labels
need not be distinct in position or active.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCoprime

open HeightApolloniusJet HeightApolloniusOmit HeightApolloniusAtlas HeightApolloniusThin
open HeightApolloniusRestriction SignSpread.ArcWitness Set MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {L : Finset (Fin n)} {S : Set Space} {P Q : Poly}

def Equation (S : Set Space) (d : ℕ) (P : Poly) :=
  P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ S, read x P = 0

def degree (d : ℕ) := 2*d^2+1

def price (d n l : ℕ) := budget (degree d) n l

theorem deficient (a : Equation S d P) (b : Equation S d Q) (cop : IsRelPrime P Q) :
    Thin (sample S) (2*d^2) :=
  thin a.1 b.1 cop a.2.1 b.2.1 (fun x => a.2.2 _ x.property) (fun x => b.2.2 _ x.property)

theorem isolated (a : Equation S d P) (b : Equation S d Q) (cop : IsRelPrime P Q)
    (iso : S ⊆ isolatedLocus p q) :
    S.encard ≤ roots (degree d) n :=
  HeightApolloniusThin.isolated (deficient a b cop) iso

theorem column (a : Equation S d P) (b : Equation S d Q) (cop : IsRelPrime P Q)
    (ev : ∀ y ∈ S, Ordinary p q i y) :
    S.encard ≤ folds (degree d) n :=
  HeightApolloniusThin.column (deficient a b cop) ev

theorem mixed (a : Equation S d P) (b : Equation S d Q) (cop : IsRelPrime P Q)
    (ev : Population p q L S) : S.encard ≤ price d n L.card :=
  HeightApolloniusThin.mixed (deficient a b cop) ev

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCoprime
