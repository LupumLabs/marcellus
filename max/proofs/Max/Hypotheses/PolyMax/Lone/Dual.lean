import Max.Hypotheses.Electrostatics.Kelvin

/-! # Inversion at a site trades its charge for the level

Sites lie in a real inner product space and are indexed by `Option ι`,
with the centre of inversion at index `none`. Invert the sites in the
unit sphere about the centre, divide every other charge by the distance
of its site from the centre, and put the charge −C at the centre
(`Kelvin.correctedSites`, `Kelvin.correctedCharges`).

Let x be an equilibrium of the original charges, with any sum W of the
weights. The inverted charges have at the image of x the field
r³ (V(x) − C) times the displacement of the image from the centre, with
r the distance of x from the centre (`Dual.dual_field`), and weights of
sum r³ (V(x) − C) + r⁵ W (`Dual.dual_mass`). So the image of x is an
equilibrium of the inverted charges exactly when C is the potential at
x (`Dual.dual_iff`). Then the potential there is minus the charge of the
centre and the weights have sum r⁵ W (`Dual.dual`): the sign of W is
kept, the charge of the centre and the level of the potential change
places, each with a change of sign.

`Kelvin.transfer_corrected` is the case W = 0. The statements rest on
the second moment of the weights about any point a at an equilibrium,
Σ wᵢ |pᵢ − a|² = V + W |x − a|² (`Dual.moment`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Electrostatics.Kelvin EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p : Option ι → V} {q : Option ι → ℝ} {x : V} {C : ℝ}

/-- At an equilibrium the sum of the weights times the squared distances of the sites from
a point a is the potential plus the sum of the weights times the squared distance of the
equilibrium from a. -/
theorem moment {κ : Type*} [Fintype κ] {s : κ → V} {t : κ → ℝ} (hx : Equilibrium s t x)
    (a : V) :
    ∑ i, dist (s i) a ^ 2 * weight s t x i =
      potential s t x + (∑ i, weight s t x i) * dist x a ^ 2 := by
  have expand (i : κ) :
      dist (s i) a ^ 2 * weight s t x i =
        ‖x - a‖ ^ 2 * weight s t x i -
          2 * inner ℝ (x - a) (weight s t x i • (x - s i)) + t i / dist x (s i) := by
    rw [dist_eq_norm,← sub_sub_sub_cancel_left a (s i) x,norm_sub_sq_real,
      real_inner_smul_right,← dist_eq_norm x (s i),weight]
    have hi := dist_ne_zero.mpr (hx.1 i)
    field_simp
  have he := hx.2
  unfold field at he
  rw [dist_eq_norm x a]
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← inner_sum,he,inner_zero_right,mul_zero,sub_zero,potential]
  ring

/-- At an equilibrium x at distance r from the centre, the inverted charges without the
centre have at the image of x weights of sum r³ times the potential plus r⁵ times the sum
of the weights at x. -/
theorem image_mass (hp : Function.Injective p) (hx : Equilibrium p q x) :
    ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i =
      dist x (p none) ^ 3 * potential p q x +
        dist x (p none) ^ 5 * ∑ i, weight p q x i := by
  have m := moment hx (p none)
  rw [Fintype.sum_option,dist_self,zero_pow two_ne_zero,zero_mul,zero_add] at m
  simp only [weight_image hp hx.1,← Finset.mul_sum,m]
  ring

/-- At an equilibrium x at distance r from the centre, the field of the inverted charges
without the centre at the image of x is r³ times the potential times the displacement of
the image from the centre. -/
theorem image_field (hp : Function.Injective p) (hx : Equilibrium p q x) :
    field (sites p) (charges p q) (inversion (p none) 1 x) =
      (dist x (p none) ^ 3 * potential p q x) • (inversion (p none) 1 x - p none) := by
  have r := dist_ne_zero.mpr (hx.1 none)
  have centre : (∑ i, weight p q x i) • x = ∑ i, weight p q x i • p i := by
    have h := hx.2
    rwa [field_eq,sub_eq_zero] at h
  have first : ∑ i : ι, weight p q x (some i) • (p (some i) - p none) =
      (∑ i, weight p q x i) • (x - p none) := by
    have all : ∑ i, weight p q x i • (p i - p none) =
        (∑ i, weight p q x i) • (x - p none) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,centre]
    rwa [Fintype.sum_option,sub_self,smul_zero,zero_add] at all
  have scale (i : ι) :
      weight (sites p) (charges p q) (inversion (p none) 1 x) i • (sites p i - p none) =
        dist x (p none) ^ 3 • (weight p q x (some i) • (p (some i) - p none)) := by
    have hi := dist_ne_zero.mpr (hp.ne (Option.some_ne_none i))
    have inv := inversion_vsub_center (p none) 1 (p (some i))
    rw [vsub_eq_sub,vsub_eq_sub] at inv
    rw [weight_image hp hx.1,sites,inv,smul_smul,smul_smul]
    congr 1
    field_simp
  have images :
      ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i •
        (sites p i - p none) =
          (dist x (p none) ^ 3 * ∑ i, weight p q x i) • (x - p none) := by
    rw [Finset.sum_congr rfl fun i _ => scale i,← Finset.smul_sum,first,smul_smul]
  have split : field (sites p) (charges p q) (inversion (p none) 1 x) =
      (∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i) •
        (inversion (p none) 1 x - p none) -
          ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i •
            (sites p i - p none) := by
    rw [field_eq]
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    abel
  have inv := inversion_vsub_center (p none) 1 x
  rw [vsub_eq_sub,vsub_eq_sub] at inv
  rw [split,image_mass hp hx,images,inv,smul_smul,smul_smul,← sub_smul]
  congr 1
  field_simp
  ring

omit [Fintype ι] in
private theorem centre_weight (p : Option ι → V) (q : Option ι → ℝ) (C : ℝ) (x : V) :
    weight (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) none =
      -(dist x (p none) ^ 3 * C) := by
  change -C / dist (inversion (p none) 1 x) (inversion (p none) 1 (p none)) ^ 3 = _
  rw [inversion_self,dist_inversion_center,one_pow,one_div,inv_pow,div_inv_eq_mul,
    neg_mul,mul_comm]

/-- At an equilibrium x at distance r from the centre, the inverted charges with the charge
−C at the centre have at the image of x weights of sum r³ (V(x) − C) plus r⁵ times the sum
of the weights at x. -/
theorem dual_mass (hp : Function.Injective p) (hx : Equilibrium p q x) (C : ℝ) :
    ∑ i, weight (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) i =
      dist x (p none) ^ 3 * (potential p q x - C) +
        dist x (p none) ^ 5 * ∑ i, weight p q x i := by
  rw [Fintype.sum_option,centre_weight]
  change _ + ∑ i, weight (sites p) (charges p q) (inversion (p none) 1 x) i = _
  rw [image_mass hp hx]
  ring

/-- At an equilibrium x at distance r from the centre, the field of the inverted charges
with the charge −C at the centre at the image of x is r³ (V(x) − C) times the displacement
of the image from the centre. -/
theorem dual_field (hp : Function.Injective p) (hx : Equilibrium p q x) (C : ℝ) :
    field (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) =
      (dist x (p none) ^ 3 * (potential p q x - C)) •
        (inversion (p none) 1 x - p none) := by
  rw [field,Fintype.sum_option,centre_weight]
  change _ • (_ - inversion (p none) 1 (p none)) +
    field (sites p) (charges p q) (inversion (p none) 1 x) = _
  rw [inversion_self,image_field hp hx,← add_smul,neg_add_eq_sub,mul_sub]

/-- Let x be an equilibrium at distance r from the centre and C the potential at x. Then
the image of x is an equilibrium of the inverted charges with the charge −C at the centre,
the potential there is minus the original charge of the centre, and the weights there have
sum r⁵ times the sum of the weights at x. -/
theorem dual (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : potential p q x = C) :
    Equilibrium (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) ∧
      potential (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) =
        -q none ∧
      ∑ i, weight (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) i =
        dist x (p none) ^ 5 * ∑ i, weight p q x i := by
  refine ⟨⟨fun i => (inversion_injective _ one_ne_zero).ne (hx.1 i),?_⟩,?_,?_⟩
  · rw [dual_field hp hx,hU,sub_self,mul_zero,zero_smul]
  · rw [potential_corrected hp hx.1,hU,sub_self,mul_zero,zero_sub]
  · rw [dual_mass hp hx,hU,sub_self,mul_zero,zero_add]

/-- For an equilibrium x, the image of x is an equilibrium of the inverted charges with the
charge −C at the centre exactly when C is the potential at x. -/
theorem dual_iff (hp : Function.Injective p) (hx : Equilibrium p q x) :
    Equilibrium (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) ↔
      potential p q x = C := by
  refine ⟨fun hy => ?_,fun h => (dual hp hx h).1⟩
  have hf := hy.2
  rw [dual_field hp hx,smul_eq_zero] at hf
  rcases hf with h | h
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (dist_ne_zero.mpr (hx.1 none))))
  · exact absurd (sub_eq_zero.mp h) ((inversion_eq_center one_ne_zero).not.mpr (hx.1 none))

end
end Max.Hypotheses.PolyMax.Lone.Dual
