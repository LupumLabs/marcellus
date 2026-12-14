import Navier.FreeSurfaceResponseCurl.WetChartHandoff.AffineMoments
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.PhaseMean

/-! Bounds on the Fourier support of the actual affine sweep integrand. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Polynomial
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (lift rational)
open GraphKinetic (DepthSpectrum)
open ResidualPolynomial (RationalParameters)
open WetVolume (VelocityProfiles)
open scoped BigOperators Pointwise

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Absolute signed harmonic width along one Cartesian phase axis. -/
def WaveBound (a : ExactSpectrum) (axis : Fin 2) (width : ℕ) : Prop :=
  ∀ ⦃k⦄, k ∈ a.support → (k axis).natAbs ≤ width

namespace WaveBound

theorem mono {a : ExactSpectrum} {axis : Fin 2} {n m : ℕ} (bound : WaveBound a axis n) (le : n ≤ m) :
    WaveBound a axis m := fun _ hk => (bound hk).trans le

private theorem zero (axis : Fin 2) (width : ℕ) : WaveBound 0 axis width := by
  intro k hk
  change k ∈ (0 : Wavevector →₀ GraphFlux.GaussianRadical).support at hk
  simp at hk

theorem rat (q : ℚ) (axis : Fin 2) : WaveBound (rational q) axis 0 := by
  classical
  intro k hk
  by_cases isZero : k = 0
  · simp [isZero]
  · rw [Finsupp.mem_support_iff] at hk
    exact False.elim (hk (by
      simp [rational, AddMonoidAlgebra.singleZeroRingHom, Ne.symm isZero]))

private theorem add {a b : ExactSpectrum} {axis : Fin 2} {w : ℕ}
    (left : WaveBound a axis w) (right : WaveBound b axis w) : WaveBound (a + b) axis w := by
  intro k hk
  by_contra! tooWide
  have vanish {term : ExactSpectrum} (bound : WaveBound term axis w) : term k = 0 :=
    Finsupp.notMem_support_iff.1 (fun within => (not_le_of_gt tooWide) (bound within))
  have nz := Finsupp.mem_support_iff.1 hk
  change a k + b k ≠ 0 at nz
  exact nz (by rw [vanish left, vanish right, add_zero])

private theorem neg {a : ExactSpectrum} {axis : Fin 2} {w : ℕ}
    (bound : WaveBound a axis w) : WaveBound (-a) axis w := by
  intro k hk
  apply bound
  rw [Finsupp.mem_support_iff] at hk ⊢
  change -a k ≠ 0 at hk
  exact fun zero => hk (by rw [zero, neg_zero])

theorem sub {a b : ExactSpectrum} {axis : Fin 2} {w : ℕ}
    (left : WaveBound a axis w) (right : WaveBound b axis w) : WaveBound (a - b) axis w :=
  sub_eq_add_neg a b ▸ add left (neg right)

theorem mul {a b : ExactSpectrum} {axis : Fin 2} {x y : ℕ}
    (left : WaveBound a axis x) (right : WaveBound b axis y) : WaveBound (a * b) axis (x + y) := by
  classical
  intro k hk
  obtain ⟨l, hl, m, hm, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_mul a b hk)
  exact (Int.natAbs_add_le (l axis) (m axis)).trans (Nat.add_le_add (left hl) (right hm))

theorem sum {ι : Type*} (indices : Finset ι) (term : ι → ExactSpectrum) {axis : Fin 2} {w : ℕ}
    (bound : ∀ i ∈ indices, WaveBound (term i) axis w) :
    WaveBound (∑ i ∈ indices, term i) axis w := by
  classical
  induction indices using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero axis w
  | @insert i indices fresh small =>
    rw [Finset.sum_insert fresh]
    exact add (bound i (Finset.mem_insert_self _ _))
      (small (fun j hj => bound j (Finset.mem_insert_of_mem hj)))

theorem chart {height : ExactSpectrum} {axis : Fin 2} {width : ℕ} (H : ℚ)
    (bound : WaveBound height axis width) : WaveBound (WetVolume.chart H height) axis width := by
  have one : WaveBound (1 : ExactSpectrum) axis width := (rat 1 axis).mono (Nat.zero_le _)
  unfold WetVolume.chart
  exact add one (by simpa only [Nat.zero_add] using (rat H⁻¹ axis).mul bound)

theorem lift_support {a : ExactSpectrum} {k : Wavevector} (inside : k ∈ (lift a).support) :
    k ∈ a.support := by
  rw [Finsupp.mem_support_iff] at inside ⊢
  intro zero
  exact inside (by change lift a k = 0; simp [zero])

end WaveBound

private def PolynomialWaveBound (a : DepthSpectrum) (axis : Fin 2) (w : ℕ) : Prop :=
  ∀ j, WaveBound (a.coeff j) axis w

private theorem poly_C {a : ExactSpectrum} {axis : Fin 2} {w : ℕ}
    (bound : WaveBound a axis w) : PolynomialWaveBound (C a) axis w := by
  intro j
  rw [coeff_C]
  split_ifs
  · exact bound
  · exact WaveBound.zero axis w

private theorem poly_sum {ι : Type*} (s : Finset ι) (a : ι → DepthSpectrum) {axis : Fin 2} {w : ℕ}
    (bound : ∀ i ∈ s, PolynomialWaveBound (a i) axis w) : PolynomialWaveBound (∑ i ∈ s, a i) axis w := by
  intro j
  change WaveBound (((lcoeff ExactSpectrum j) (∑ i ∈ s, a i))) axis w
  rw [map_sum]
  exact WaveBound.sum s _ fun i hi => bound i hi j

private theorem poly_mul {a b : DepthSpectrum} {axis : Fin 2} {x y : ℕ}
    (left : PolynomialWaveBound a axis x) (right : PolynomialWaveBound b axis y) :
    PolynomialWaveBound (a * b) axis (x + y) := by
  intro j
  rw [coeff_mul]
  exact WaveBound.sum _ _ fun k _ => (left k.1).mul (right k.2)

private theorem poly_pow {a : DepthSpectrum} {axis : Fin 2} {w : ℕ}
    (bound : PolynomialWaveBound a axis w) (j : ℕ) : PolynomialWaveBound (a ^ j) axis (j * w) := by
  induction j with
  | zero =>
    have one : WaveBound (1 : ExactSpectrum) axis 0 := WaveBound.rat 1 axis
    simpa only [pow_zero, Nat.zero_mul, map_one] using poly_C one
  | succ j earlier =>
    rw [pow_succ, Nat.succ_mul]
    exact poly_mul earlier bound

private theorem poly_affine {r₀ r₁ : ExactSpectrum} {axis : Fin 2} {w : ℕ}
    (first : WaveBound r₀ axis w) (last : WaveBound r₁ axis w) :
    PolynomialWaveBound (affineChart r₀ r₁) axis w := by
  intro j
  rw [affineChart, coeff_add, coeff_C_mul_X]
  apply WaveBound.add (poly_C first j)
  split_ifs
  · exact last.sub first
  · exact WaveBound.zero axis w

private theorem poly_kinetic (p : RationalParameters) (u : VelocityProfiles) {axis : Fin 2} {v : ℕ}
    (vel : ∀ i, PolynomialWaveBound (u i) axis v) :
    PolynomialWaveBound (kineticPolynomial p u) axis (2 * v) := by
  unfold kineticPolynomial
  have square (i : Fin 3) : PolynomialWaveBound (u i ^ 2) axis (2 * v) := poly_pow (vel i) 2
  simpa only [Nat.zero_add] using
    poly_mul (poly_C (WaveBound.rat _ axis)) (poly_sum Finset.univ _ fun i _ => square i)

/-- Two velocity factors and at most 2d+1 graph factors bound the
frequency of every temporal moment, including either signed correction. -/
theorem affineMoment_waveBound (p : RationalParameters) (u : VelocityProfiles)
    (r₀ r₁ : ExactSpectrum) (moment : ℕ → ℚ) (d : ℕ) (axis : Fin 2) (v g : ℕ)
    (vel : ∀ i j, WaveBound ((u i).coeff j) axis v)
    (degree : ∀ i, (u i).natDegree ≤ d)
    (first : WaveBound r₀ axis g) (last : WaveBound r₁ axis g) :
    WaveBound (momentSpectrum moment (affineWorkPolynomial p.depth r₀ r₁ (kineticPolynomial p u)))
      axis (2 * v + (2 * d + 1) * g) := by
  let a := kineticPolynomial p u
  let q := affineChart r₀ r₁
  have kine := poly_kinetic p u vel
  have depthBound : a.natDegree ≤ 2 * d := by
    unfold a kineticPolynomial
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sum_le_of_forall_le Finset.univ _ fun i _ => natDegree_pow_le_of_le 2 (degree i)
  have compBound : PolynomialWaveBound (a.comp q) axis (2 * v + 2 * d * g) := by
    rw [comp_eq_sum_left, Polynomial.sum]
    apply poly_sum
    intro j near
    have term := poly_mul (poly_C (kine j)) (poly_pow (poly_affine first last) j)
    intro k
    have leJ := (le_natDegree_of_mem_supp j near).trans depthBound
    exact (term k).mono (Nat.add_le_add_left (Nat.mul_le_mul_right g leJ) _)
  have δ := (WaveBound.rat p.depth axis).mul (last.sub first)
  have work := poly_mul (poly_C δ) compBound
  unfold momentSpectrum
  apply WaveBound.sum
  intro k _
  apply ((work k).mul (WaveBound.rat _ axis)).mono
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- When both grid counts exceed the corresponding width, every nonzero
wave is resolved along at least one Cartesian axis. -/
theorem affineMoment_resolved {a : ExactSpectrum} {nx ny bx yWidth : ℕ}
    (first : WaveBound a 0 bx) (last : WaveBound a 1 yWidth) (wx : bx < nx) (wy : yWidth < ny) :
    ∀ k ∈ (lift a).support, k ≠ 0 → ¬(nx : ℤ) ∣ k 0 ∨ ¬(ny : ℤ) ∣ k 1 := by
  intro k inside nonzero
  have wave := WaveBound.lift_support inside
  by_cases x : k 0 = 0
  · right
    have y : k 1 ≠ 0 := by
      intro y
      apply nonzero
      funext i
      fin_cases i
      · exact x
      · exact y
    exact no_alias_of_lt_natAbs y ((last wave).trans_lt wy)
  · exact Or.inl (no_alias_of_lt_natAbs x ((first wave).trans_lt wx))

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
