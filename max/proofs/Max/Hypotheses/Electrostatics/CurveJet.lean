import Max.Hypotheses.Electrostatics.CoulombDerivative
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination

/-! # Fourth moments on exceptional Coulomb arcs

At a point on a twice differentiable arc, put `u = q / d`, `b = d' / d`
and `g = (d²)'' / (2 d²)` separately for each source. The first three
moments of `b` against the signed potential contributions `u` vanish.
The fourth controls two orthogonal quadratic expressions in the jets.
All derivatives are taken with fixed sites and charges.
-/

namespace Max.Hypotheses.Electrostatics.CurveJet

open scoped Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Signed contribution of a site to the potential. -/
def mass (p : ι → V) (q : ι → ℝ) (x : V) (i : ι) : ℝ :=
  q i / dist x (p i)

/-- Logarithmic rate of change of the distance. -/
def rate (p : ι → V) (x v : V) (i : ι) : ℝ :=
  inner ℝ (x - p i) v / dist x (p i) ^ 2

/-- Second derivative of the squared distance divided by twice its value. -/
def bend (p : ι → V) (x v a : V) (i : ι) : ℝ :=
  (inner ℝ (x - p i) a + inner ℝ v v) / dist x (p i) ^ 2

variable {p : ι → V} {q : ι → ℝ} {γ : ℝ → V} {t : ℝ}

private theorem hasDerivAt_dist (hd : DifferentiableAt ℝ γ t) (i : ι)
    (away : γ t ≠ p i) :
    HasDerivAt (fun s => dist (γ s) (p i))
      (dist (γ t) (p i) * rate p (γ t) (deriv γ t) i) t := by
  have hn := (hd.hasDerivAt.sub_const (p i)).norm_sq
  simp only [← dist_eq_norm] at hn
  have nz := dist_ne_zero.mpr away
  have h := hn.sqrt (pow_ne_zero 2 nz)
  simp only [Real.sqrt_sq dist_nonneg] at h
  convert! h using 1
  unfold rate
  field_simp

theorem hasDerivAt_rate (hd : DifferentiableAt ℝ γ t)
    (ha : DifferentiableAt ℝ (deriv γ) t) (i : ι) (away : γ t ≠ p i) :
    HasDerivAt (fun s => rate p (γ s) (deriv γ s) i)
      (bend p (γ t) (deriv γ t) (deriv (deriv γ) t) i -
        2 * rate p (γ t) (deriv γ t) i ^ 2) t := by
  have h := (hd.hasDerivAt.sub_const (p i)).inner ℝ ha.hasDerivAt
  have hn := (hd.hasDerivAt.sub_const (p i)).norm_sq
  simp only [← dist_eq_norm] at hn
  have nz := dist_ne_zero.mpr away
  convert! h.fun_div hn (pow_ne_zero 2 nz) using 1
  unfold rate bend
  field_simp

theorem hasDerivAt_mass (hd : DifferentiableAt ℝ γ t) (i : ι) (away : γ t ≠ p i) :
    HasDerivAt (fun s => mass p q (γ s) i)
      (-mass p q (γ t) i * rate p (γ t) (deriv γ t) i) t := by
  have nz := dist_ne_zero.mpr away
  convert! (hasDerivAt_const t (q i)).fun_div (hasDerivAt_dist hd i away) nz using 1
  unfold mass
  field_simp
  ring

theorem hasDerivAt_weight (hd : DifferentiableAt ℝ γ t) (i : ι) (away : γ t ≠ p i) :
    HasDerivAt (fun s => weight p q (γ s) i)
      (-3 * weight p q (γ t) i * rate p (γ t) (deriv γ t) i) t := by
  have nz := dist_ne_zero.mpr away
  convert! (hasDerivAt_const t (q i)).fun_div ((hasDerivAt_dist hd i away).fun_pow 3)
    (pow_ne_zero 3 nz) using 1
  unfold weight
  norm_num
  field_simp


variable [Fintype ι]

private theorem sum_jet_zero {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (hd : ∀ i, HasDerivAt (f i) (g i) t)
    (hz : ∀ᶠ s in 𝓝 t, ∑ i, f i s = 0) : ∑ i, g i = 0 := by
  have he : (fun s => ∑ i, f i s) =ᶠ[𝓝 t] fun _ => 0 := hz
  rw [← (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).deriv,
    he.deriv_eq, deriv_const]

/-- A local exceptional curve with two derivatives. Continuity of the
second derivative and regularity of the parametrization are unnecessary. -/
def Arc (p : ι → V) (q : ι → ℝ) (γ : ℝ → V) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, Exceptional p q (γ s) ∧ DifferentiableAt ℝ γ s ∧
    DifferentiableAt ℝ (deriv γ) s

theorem Arc.near (h : Arc p q γ t) : ∀ᶠ s in 𝓝 t, Arc p q γ s :=
  Filter.Eventually.eventually_nhds h

private theorem Arc.first (h : Arc p q γ t) (f : ι → ℝ)
    (hz : ∀ᶠ s in 𝓝 t, ∑ i, weight p q (γ s) i * f i = 0) :
    ∑ i, weight p q (γ t) i * rate p (γ t) (deriv γ t) i * f i = 0 := by
  obtain ⟨he, hd, _⟩ := Filter.Eventually.self_of_nhds h
  have e := sum_jet_zero (fun i =>
    (hasDerivAt_weight (q := q) hd i (he.1.1 i)).mul_const (f i)) hz
  apply mul_left_cancel₀ (by norm_num : (-3 : ℝ) ≠ 0)
  simpa only [Finset.mul_sum, ← mul_assoc, mul_zero] using e

private theorem Arc.second (h : Arc p q γ t) (f : ι → ℝ)
    (hz : ∀ᶠ s in 𝓝 t, ∑ i, weight p q (γ s) i * f i = 0) :
    ∑ i, weight p q (γ t) i * (bend p (γ t) (deriv γ t) (deriv (deriv γ) t) i -
      5 * rate p (γ t) (deriv γ t) i ^ 2) * f i = 0 := by
  obtain ⟨he, hd, ha⟩ := Filter.Eventually.self_of_nhds h
  have near : ∀ᶠ s in 𝓝 t, ∑ i, weight p q (γ s) i * rate p (γ s) (deriv γ s) i * f i = 0 := by
    filter_upwards [h.near, hz.eventually_nhds] with s hs hy using hs.first f hy
  refine (Finset.sum_congr rfl ?_).trans (sum_jet_zero (fun i =>
    ((hasDerivAt_weight (q := q) hd i (he.1.1 i)).fun_mul
      (hasDerivAt_rate hd ha i (he.1.1 i))).mul_const (f i)) near)
  intro i _
  ring


/-- Differentiate the exceptional equations twice against an affine function
on the sites. The test remains fixed during differentiation. -/
theorem Arc.test (h : Arc p q γ t) (f : ι → ℝ) (z : V) (c : ℝ)
    (hf : ∀ i, f i = (inner ℝ (γ t - p i) z + c) / dist (γ t) (p i) ^ 2) :
    (∑ i, mass p q (γ t) i * f i) = 0 ∧
    (∑ i, mass p q (γ t) i * rate p (γ t) (deriv γ t) i * f i) = 0 ∧
    (∑ i, mass p q (γ t) i * (bend p (γ t) (deriv γ t) (deriv (deriv γ) t) i -
      5 * rate p (γ t) (deriv γ t) i ^ 2) * f i) = 0 := by
  let F (i : ι) := inner ℝ (γ t - p i) z + c
  have hz : ∀ᶠ s in 𝓝 t, ∑ i, weight p q (γ s) i * F i = 0 := by
    filter_upwards [show ∀ᶠ s in 𝓝 t, Exceptional p q (γ s) from
      Filter.Eventually.mono h fun _ hs => hs.1] with s hs
    obtain ⟨_, hw, hp⟩ := (exceptional_iff ..).mp hs
    simp only [F, inner_sub_left, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← real_inner_smul_left,
      ← sum_inner, ← Finset.sum_smul, zero_smul, hp, hw, inner_zero_left, zero_mul, sub_zero, add_zero]
  have eq (i : ι) : mass p q (γ t) i * f i = weight p q (γ t) i * F i := by
    have hn := dist_ne_zero.mpr ((Filter.Eventually.self_of_nhds h).1.1.1 i)
    rw [hf, mass, weight]
    unfold F
    field_simp
  refine ⟨by simpa only [eq] using hz.self_of_nhds, ?_, ?_⟩
  · refine (Finset.sum_congr rfl ?_).trans (h.first F hz)
    intro i _
    rw [mul_right_comm, eq, mul_right_comm]
  · refine (Finset.sum_congr rfl ?_).trans (h.second F hz)
    intro i _
    rw [mul_right_comm, eq, mul_right_comm]

/-- The rate has vanishing signed moments through degree three. -/
theorem Arc.vanishing (h : Arc p q γ t) :
    (∑ i, mass p q (γ t) i * rate p (γ t) (deriv γ t) i) = 0 ∧
    (∑ i, mass p q (γ t) i * rate p (γ t) (deriv γ t) i ^ 2) = 0 ∧
    (∑ i, mass p q (γ t) i * rate p (γ t) (deriv γ t) i ^ 3) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h.test (rate p (γ t) (deriv γ t)) (deriv γ t) 0
    (by intro i; rw [rate, add_zero])
  have hb := (h.test (bend p (γ t) (deriv γ t) (deriv (deriv γ) t))
    (deriv (deriv γ) t) (inner ℝ (deriv γ t) (deriv γ t)) (fun _ => rfl)).2.1
  refine ⟨h1, by simpa only [sq, mul_assoc] using h2, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (5 : ℝ) ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  have hsub := congrArg₂ (fun x y : ℝ => x - y) hb h3
  rw [← Finset.sum_sub_distrib, sub_zero] at hsub
  refine (Finset.sum_congr rfl ?_).trans hsub
  intro i _
  ring


/-- Fourth power of the logarithmic distance rate, weighted by the
contributions to the potential. It only uses the position and tangent. -/
def fourth (u b : ι → ℝ) : ℝ := ∑ i, u i * b i ^ 4

/-- Signed moments of the two normalized distance derivatives. -/
structure Moments (u b g : ι → ℝ) : Prop where
  first : ∑ i, u i * b i = 0
  second : ∑ i, u i * b i ^ 2 = 0
  third : ∑ i, u i * b i ^ 3 = 0
  mean : ∑ i, u i * g i = 0
  mixed : ∑ i, u i * b i * g i = 0
  quadratic : ∑ i, u i * b i ^ 2 * g i = (7 / 3) * fourth u b
  square : ∑ i, u i * g i ^ 2 = (35 / 3) * fourth u b

/-- Differentiating the cubic moment identity only requires the second
derivative of the arc. It determines the mixed moment in degree four. -/
theorem Arc.moments (h : Arc p q γ t) :
    Moments (mass p q (γ t)) (rate p (γ t) (deriv γ t))
      (bend p (γ t) (deriv γ t) (deriv (deriv γ) t)) := by
  obtain ⟨he, hd, ha⟩ := Filter.Eventually.self_of_nhds h
  let u := mass p q (γ t)
  let b := rate p (γ t) (deriv γ t)
  let g := bend p (γ t) (deriv γ t) (deriv (deriv γ) t)
  obtain ⟨h0, h1, h2⟩ := h.test g (deriv (deriv γ) t)
    (inner ℝ (deriv γ t) (deriv γ t)) (fun _ => rfl)
  have e := sum_jet_zero (fun i =>
    (hasDerivAt_mass (q := q) hd i (he.1.1 i)).fun_mul
      ((hasDerivAt_rate hd ha i (he.1.1 i)).fun_pow 3))
    (h.near.mono fun _ hs => hs.vanishing.2.2)
  have h4 : ∑ i, u i * b i ^ 2 * g i = (7 / 3) * fourth u b := by
    apply sub_eq_zero.mp
    rw [fourth, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have e' := congrArg (fun x : ℝ => 1 / 3 * x) e
    rw [Finset.mul_sum, mul_zero] at e'
    refine (Finset.sum_congr rfl ?_).trans e'
    intro i _
    unfold b u g
    norm_num
    ring
  refine ⟨h.vanishing.1, h.vanishing.2.1, h.vanishing.2.2, h0, h1, h4, ?_⟩
  change ∑ i, u i * g i ^ 2 = 35 / 3 * fourth u b
  have hs : ∑ i, u i * g i ^ 2 - 5 * ∑ i, u i * b i ^ 2 * g i = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl ?_).trans h2
    intro i _
    change u i * g i ^ 2 - 5 * (u i * b i ^ 2 * g i) = u i * (g i - 5 * b i ^ 2) * g i
    ring
  rw [h4] at hs
  linear_combination hs

end
end Max.Hypotheses.Electrostatics.CurveJet
