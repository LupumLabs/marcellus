import Max.BackwardEuler.BackwardEulerAlgebraicBoundary
import Max.BackwardEuler.BackwardEulerSelectedRootMoments

/-! # An exact algebraic Euler witness at a rational cutoff -/

namespace Max.BackwardEulerAlgebraicBoundary

open BackwardEulerSelectedRootMoments (Problem Certificate)
open SelectedRoot (Limits Section Reduction value)
open scoped BigOperators

set_option autoImplicit false

private def problem : Problem 6 where
  cutoff := cutoff
  scale := 17 / 30
  degrees := #v[0, 1, 2, 3, 4, 5]

private def limits : Limits where
  maxCoefficients := 13
  maxCoefficientBits := 512
  maxClaims := 16
  maxDegree := 5
  maxConvolutionWork := 10000

private def rootSection : Section where
  poly := [3760, -10716, 7245]
  lower := 1 / 2
  upper := 2 / 3

private def nodes : Fin 3 → RationalPolynomial :=
  ![[cutoff], [0, 1], [3572 / 2415, -1]]

private def masses : Fin 3 → RationalPolynomial :=
  let endpoint : RationalPolynomial := [245 / 1536]
  let firstRoot : RationalPolynomial := [184421 / 306816, -18805605 / 76908544]
  ![endpoint, firstRoot, (RationalPolynomial.sub [1] endpoint).sub firstRoot]

private def withoutReduction (p : RationalPolynomial) : Reduction := ⟨[], p⟩

private def candidate : Certificate 3 6 where
  bracket := rootSection
  atoms := Vector.ofFn fun j =>
    ⟨nodes j, masses j, withoutReduction ((nodes j).sub [cutoff]),
      withoutReduction (RationalPolynomial.sub [1] (nodes j)), withoutReduction (masses j)⟩
  normalization := ⟨[], []⟩
  moments := Vector.replicate 6 ⟨[], []⟩

/-- Generate the quotient for this fixed quadratic by cancelling highest terms first. -/
private def reduce (p : RationalPolynomial) : Reduction :=
  let quotient := (List.range p.length).reverse.foldl (fun quotient d =>
    if 2 ≤ d then
      let remainder := p.sub (rootSection.poly.mul quotient)
      let coefficient := remainder[d]?.getD 0 / 7245
      quotient.add (List.replicate (d - 2) 0 ++ [coefficient])
    else quotient) []
  ⟨quotient, p.sub (rootSection.poly.mul quotient)⟩

private def certificate : Certificate 3 6 :=
  { candidate with moments := Vector.ofFn fun i => reduce (candidate.powerResidual problem i) }

set_option maxRecDepth 4096 in
private theorem accepted : certificate.check limits problem = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem degreeCapRefused : certificate.check { limits with maxDegree := 4 } problem = false := by
  decide +kernel

set_option maxRecDepth 4096 in
example : certificate.check limits { problem with cutoff := 1 / 5 } = false := by decide +kernel

set_option maxRecDepth 4096 in
example : certificate.check limits { problem with scale := 1 } = false := by decide +kernel

private def oversizedDegree : Problem 6 := { problem with degrees := #v[0, 1, 2, 3, 4, 1000000] }

private def oversizedLimits : Limits :=
  { limits with maxDegree := 1000000, maxConvolutionWork := 30000000000000 }

private theorem oversizedExpansionRefused :
    candidate.withinLimits oversizedLimits oversizedDegree = false := by
  decide +kernel

private theorem oversizedInputRefused : candidate.check oversizedLimits oversizedDegree = false := by
  simp only [Certificate.check, oversizedExpansionRefused, Bool.false_eq_true, if_false]

example : candidate.withinLimits { oversizedLimits with maxCoefficients := 2000003 } oversizedDegree = true := by
  decide +kernel

private def widthProblem : Problem 1 := ⟨1 / 2, 1, #v[10000]⟩

-- Admit the work estimate here to exercise the independent width check.
private def widthLimits : Limits := ⟨20002, 32, 5, 10000, 2000000000⟩

private def widthCertificate : Certificate 1 1 where
  bracket := ⟨[0, 1], -1 / 2, 1 / 2⟩
  atoms := #v[⟨[1, 1], [1], withoutReduction [1 / 2, 1], ⟨[-1], []⟩, withoutReduction [1]⟩]
  normalization := ⟨[], []⟩
  moments := #v[⟨[], []⟩]

example : widthCertificate.withinLimits widthLimits widthProblem = true := by decide +kernel

example : widthCertificate.check widthLimits { widthProblem with degrees := #v[0] } = true := by
  decide +kernel

private def emptyMassCertificate : Certificate 1 1 :=
  { widthCertificate with atoms := widthCertificate.atoms.map fun atom => { atom with mass := [] } }

example : emptyMassCertificate.withinLimits widthLimits { widthProblem with degrees := #v[0] } =
    false := by decide +kernel

private def mixedDegreeProblem : Problem 2 := ⟨1 / 2, 1, #v[2, 0]⟩

private def mixedDegreeCertificate : Certificate 1 2 :=
  ⟨widthCertificate.bracket, widthCertificate.atoms, widthCertificate.normalization,
    Vector.replicate 2 ⟨[], []⟩⟩

private def mixedDegreeLimits : Limits := ⟨6, 32, 6, 2, 80⟩

example : mixedDegreeCertificate.withinLimits mixedDegreeLimits mixedDegreeProblem = true := by
  decide +kernel

example : mixedDegreeCertificate.withinLimits { mixedDegreeLimits with maxCoefficients := 5 }
    mixedDegreeProblem = false := by decide +kernel

example : mixedDegreeCertificate.withinLimits { mixedDegreeLimits with maxConvolutionWork := 79 }
    mixedDegreeProblem = false := by decide +kernel

private def noMomentCertificate : Certificate 1 0 :=
  ⟨widthCertificate.bracket, widthCertificate.atoms.map fun atom => { atom with mass := [1, 0, 0] },
    widthCertificate.normalization, #v[]⟩

example : noMomentCertificate.check { widthLimits with maxCoefficients := 3 }
    ⟨1 / 2, 1, #v[]⟩ = true := by decide +kernel

set_option maxRecDepth 4096 in
example : (RationalPolynomial.powChecked 32 [1, 1] 34).isSome = true := by decide +kernel

set_option maxRecDepth 4096 in
example : RationalPolynomial.powChecked 32 [1, 1] 35 = none := by decide +kernel

set_option maxRecDepth 4096 in
example : RationalPolynomial.powChecked 32 [1, 1] 10000 = none := by decide +kernel

set_option maxRecDepth 4096 in
example : widthCertificate.check widthLimits widthProblem = false := by decide +kernel

private def monomialCertificate : Certificate 1 1 :=
  { widthCertificate with
    bracket := ⟨[-1, 1], 1 / 2, 3 / 2⟩
    atoms := #v[⟨[0, 1], [1], withoutReduction [-1 / 2, 1], ⟨[-1], []⟩, withoutReduction [1]⟩] }

private def convolutionLimits : Limits := { widthLimits with maxConvolutionWork := 10000 }

example : monomialCertificate.withinLimits widthLimits widthProblem = true := by decide +kernel

example : monomialCertificate.check convolutionLimits { widthProblem with degrees := #v[0] } = true := by
  decide +kernel

private theorem monomialWorkRefused :
    monomialCertificate.withinLimits convolutionLimits widthProblem = false := by
  decide +kernel

example : monomialCertificate.check convolutionLimits widthProblem = false := by
  simp only [Certificate.check, monomialWorkRefused, Bool.false_eq_true, if_false]

set_option maxRecDepth 4096 in
example : certificate.check { limits with maxConvolutionWork := certificate.convolutionWork problem }
    problem = true := by decide +kernel

set_option maxRecDepth 4096 in
example : certificate.withinLimits
    { limits with maxConvolutionWork := certificate.convolutionWork problem - 1 } problem = false := by
  decide +kernel

/-- The checked one-root witness gives an exact three-node law at the cutoff. -/
theorem exists_law : ∃ node mass : Fin 3 → ℝ, (∀ i, 0 < mass i) ∧ Law node mass := by
  obtain ⟨θ, _, _, law⟩ := Certificate.check_sound accepted
  refine ⟨fun i => value θ (certificate.node i), fun i => value θ (certificate.mass i),
    law.positive, ⟨fun i => (law.positive i).le, law.support, ?_⟩⟩
  intro k
  have same := law.moments k
  have degree : problem.degree k = k.val := by fin_cases k <;> rfl
  rw [degree] at same
  fin_cases k <;> norm_num [Problem.target, problem, moment] at same ⊢ <;> exact same

/-- info: 'Max.BackwardEulerAlgebraicBoundary.exists_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_law

end Max.BackwardEulerAlgebraicBoundary
