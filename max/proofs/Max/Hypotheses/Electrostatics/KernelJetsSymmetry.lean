import Max.Hypotheses.Electrostatics.KernelJetsOrbit
import Max.Hypotheses.Electrostatics.KernelJetsReproduce

/-! # Symmetry reduction for the quartic and sextic layers

Summing over sign changes and horizontal exchange leaves two terms in
each reproducing kernel. The resulting four scalar coefficients work
simultaneously at every point of the sphere.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic Cubic.Orbit
open scoped RealInnerProductSpace

private def unit (x y z : ℝ) (eq : x ^ 2 + y ^ 2 + z ^ 2 = 1) : UnitNode Ambient :=
  ⟨!₂[x, y, z], by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simpa [Matrix.cons_val_two] using eq⟩

private def horiz (a : UnitNode Ambient) (b : Bool) : ℝ :=
  if b then a.val 0 else a.val 1

/-- The 16 signed coordinate permutations fixing the vertical axis as a line. -/
def node (a : UnitNode Ambient) (i : Bool × Signs) : UnitNode Ambient :=
  unit (Orbit.sign i.2.1 * horiz a i.1) (Orbit.sign i.2.2.1 * horiz a (!i.1))
    (Orbit.sign i.2.2.2 * a.val 2) (by
      simp only [mul_pow, sign_sq, one_mul]
      cases i.1 <;> simpa [horiz, add_comm] using sphere_eq a)

theorem support (a : UnitNode Ambient) (i : Bool × Signs) {s : ℝ}
    (ha : xy a.val = 0 ∨ a.val 2 ^ 2 = s) :
    xy (node a i).val = 0 ∨ (node a i).val 2 ^ 2 = s := by
  rcases ha with ha | ha
  · left
    change Orbit.sign i.2.1 * horiz a i.1 * (Orbit.sign i.2.2.1 * horiz a (!i.1)) = 0
    change a.val 0 * a.val 1 = 0 at ha
    rw [mul_mul_mul_comm]
    cases i.1 <;> simp [horiz, ha, mul_comm (a.val 1) (a.val 0)]
  · right
    change (Orbit.sign i.2.2.2 * a.val 2) ^ 2 = s
    rw [mul_pow, sign_sq, one_mul, ha]

private theorem node_inner (a : UnitNode Ambient) (b : Bool) (i : Signs) (z : Ambient) :
    ⟪(node a (b, i)).val, z⟫ = Orbit.sign i.1 * (horiz a b * z 0) +
      Orbit.sign i.2.1 * (horiz a (!b) * z 1) + Orbit.sign i.2.2 * (a.val 2 * z 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply, ← mul_assoc]
  rfl

theorem orbit_sum (P : ℝ → ℝ) (Q : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ x y z, signedSum P x y z = Q (x ^ 2) (y ^ 2) (z ^ 2))
    (a : UnitNode Ambient) (z : Ambient) :
    ∑ i, P ⟪(node a i).val, z⟫ =
      Q (a.val 0 ^ 2 * z 0 ^ 2) (a.val 1 ^ 2 * z 1 ^ 2) (a.val 2 ^ 2 * z 2 ^ 2) +
      Q (a.val 1 ^ 2 * z 0 ^ 2) (a.val 0 ^ 2 * z 1 ^ 2) (a.val 2 ^ 2 * z 2 ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp only [node_inner]
  change ∑ b, signedSum P (horiz a b * z 0) (horiz a (!b) * z 1) (a.val 2 * z 2) = _
  simp [h, mul_pow, horiz]

/- The two triples of squared coordinates belong to the evaluation point
and the integration variable, respectively. We keep the sum unnormalized
so each repeated point contributes one positive term. -/
private theorem four (x y t u v s : ℝ)
    (a : x + y + t = 1) (b : u + v + s = 1) :
    Q₄ (x * u) (y * v) (t * s) + Q₄ (y * u) (x * v) (t * s) =
      16 * ((35 * t ^ 2 - 30 * t + 3) / 8) * ((35 * s ^ 2 - 30 * s + 3) / 8) +
      35 / 4 * ((1 - t) ^ 2 - 8 * x * y) * ((1 - s) ^ 2 - 8 * u * v) := by
  rw [show y = 1 - t - x by linarith, show v = 1 - s - u by linarith]
  unfold Q₄ m₄ m₂
  ring

private theorem six (x y t u v s : ℝ)
    (a : x + y + t = 1) (b : u + v + s = 1) :
    Q₆ (x * u) (y * v) (t * s) + Q₆ (y * u) (x * v) (t * s) =
      16 * ((231 * t ^ 3 - 315 * t ^ 2 + 105 * t - 5) / 16) *
        ((231 * s ^ 3 - 315 * s ^ 2 + 105 * s - 5) / 16) +
      63 / 16 * ((11 * t - 1) * ((1 - t) ^ 2 - 8 * x * y)) *
        ((11 * s - 1) * ((1 - s) ^ 2 - 8 * u * v)) := by
  rw [show y = 1 - t - x by linarith, show v = 1 - s - u by linarith]
  unfold Q₆ m₆ m₄ m₂
  ring

private def north : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩

private theorem zonal {n : ℕ} {P : ℝ → ℝ}
    (layer : ∀ a : UnitNode Ambient, Band.Layer n (fun z => P ⟪a.val,z⟫)) :
    Band.Layer n (fun z : Ambient => P (z 2)) := by
  simpa [north, EuclideanSpace.inner_single_left] using layer north

/-- Evaluate a layer sum by pairing the sum of its zonal kernels with the layer. -/
theorem orbit_pairing {n : ℕ} {f : Ambient → ℝ} {P : ℝ → ℝ}
    (hf : Band.Layer n f) (layer : ∀ a : UnitNode Ambient, Band.Layer n (fun z => P ⟪a.val,z⟫))
    {c : ℝ} (ne : c ≠ 0)
    (reproduce : ∀ a : UnitNode Ambient, Band.pair (fun z => P ⟪a.val,z⟫) f = f a.val / c)
    (a : UnitNode Ambient) :
    ∑ i, f (node a i).val =
      Band.pairing (∑ i, restrict (layer (node a i)).1) (restrict hf.1) * c := by
  rw [map_sum, LinearMap.sum_apply]
  change _ = (∑ i, Band.pair (fun z => P ⟪(node a i).val,z⟫) f) * c
  simp_rw [reproduce]
  rw [← Finset.sum_div, div_mul_cancel₀ _ ne]

/- Pair the orbit sum of reproducing kernels with the arbitrary test.
Both coefficients are independent of the evaluation point. -/
private theorem projection {n : ℕ} {f T : Ambient → ℝ} {P : ℝ → ℝ}
    (hf : Band.Layer n f) (layer : ∀ a : UnitNode Ambient, Band.Layer n (fun z => P ⟪a.val,z⟫))
    (hT : T ∈ space Ambient (n+1)) {c : ℝ} (ne : c ≠ 0)
    (reproduce : ∀ a : UnitNode Ambient, Band.pair (fun z => P ⟪a.val,z⟫) f = f a.val / c)
    (w : ℝ) (formula : ∀ a z : UnitNode Ambient,
      ∑ i, P ⟪(node a i).val, z.val⟫ =
        16 * P (a.val 2) * P (z.val 2) + w * T a.val * T z.val) :
    ∃ A B : ℝ, ∀ a : UnitNode Ambient,
      ∑ i, f (node a i).val = A * P (a.val 2) + B * T a.val := by
  refine ⟨16 * c * Band.pair (fun z => P (z 2)) f, w * c * Band.pair T f, fun a => ?_⟩
  have sum : ∑ i, restrict (layer (node a i)).1 =
      (16 * P (a.val 2)) • restrict (zonal layer).1 + (w * T a.val) • restrict hT := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_add,
      Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact formula a z
  rw [orbit_pairing hf layer ne reproduce a, sum, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change (16 * P (a.val 2) * Band.pair (fun z => P (z 2)) f + w * T a.val * Band.pair T f) * c = _
  ring

theorem orbit_four {g : Ambient → ℝ} (hg : Band.Layer 3 g) :
    ∃ A B : ℝ, ∀ a : UnitNode Ambient,
      ∑ i, g (node a i).val = symFour A B (a.val 2 ^ 2) (R a.val) := by
  have mem : R ∈ space Ambient 4 := by
    have eq : R = H₄ - (3 : ℝ) • (fun z : Ambient => P₄ (z 2)) := by
      funext z
      simp [H₄]
    rw [eq]
    exact Submodule.sub_mem _ H₄_layer.1 ((zonal P₄_layer).smul _).1
  have formula (a z : UnitNode Ambient) :
      ∑ i, P₄ ⟪(node a i).val, z.val⟫ =
        16 * P₄ (a.val 2) * P₄ (z.val 2) + 35 / 4 * R a.val * R z.val := by
    rw [orbit_sum P₄ Q₄ signed_four, four _ _ _ _ _ _ (sphere_eq a) (sphere_eq z)]
    simp only [P₄, R_apply, ← pow_mul]
  obtain ⟨A, B, sum⟩ := projection hg P₄_layer mem (by norm_num : (9:ℝ) ≠ 0)
    (fun a => reproduce_four a hg) _ formula
  refine ⟨A, B, fun a => ?_⟩
  rw [sum]
  simp only [P₄, symFour, ← pow_mul]

theorem orbit_six {h : Ambient → ℝ} (hh : Band.Layer 5 h) :
    ∃ C D : ℝ, ∀ a : UnitNode Ambient,
      ∑ i, h (node a i).val = symSix C D (a.val 2 ^ 2) (R a.val) := by
  let T (z : Ambient) := (11 * z 2 ^ 2 - 1) * R z
  have mem : T ∈ space Ambient 6 := by
    have eq : T = (1/2 : ℝ) • H₆ + (fun z : Ambient => P₆ (z 2)) := by
      funext z
      simp only [T, H₆, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq]
    exact Submodule.add_mem _ (H₆_layer.smul _).1 (zonal P₆_layer).1
  have formula (a z : UnitNode Ambient) :
      ∑ i, P₆ ⟪(node a i).val, z.val⟫ =
        16 * P₆ (a.val 2) * P₆ (z.val 2) + 63 / 16 * T a.val * T z.val := by
    rw [orbit_sum P₆ Q₆ signed_six, six _ _ _ _ _ _ (sphere_eq a) (sphere_eq z)]
    simp only [P₆, T, R_apply, ← pow_mul]
  obtain ⟨C, D, sum⟩ := projection hh P₆_layer mem (by norm_num : (13:ℝ) ≠ 0)
    (fun a => reproduce_six a hh) _ formula
  refine ⟨C, D, fun a => ?_⟩
  rw [sum]
  simp only [P₆, T, symSix, ← pow_mul, mul_assoc]

/-- Strict positivity on the meridians and one pair of latitudes forces
simultaneous strict inequalities at the two extremal longitudes. -/
theorem symmetry_signs {g h : Ambient → ℝ} {s : ℝ}
    (hg : Band.Layer 3 g) (hh : Band.Layer 5 h) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (outer : ∀ u : UnitNode Ambient, xy u.val = 0 ∨ u.val 2 ^ 2 = s → 0 < g u.val + h u.val) :
    ∃ A B C D : ℝ,
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < symFour A B t ((1 - t) ^ 2) + symSix C D t ((1 - t) ^ 2)) ∧
      0 < symFour A B s (-((1 - s) ^ 2)) + symSix C D s (-((1 - s) ^ 2)) := by
  obtain ⟨A, B, h₄⟩ := orbit_four hg
  obtain ⟨C, D, h₆⟩ := orbit_six hh
  have pos (a : UnitNode Ambient) (ha : xy a.val = 0 ∨ a.val 2 ^ 2 = s) :
      0 < symFour A B (a.val 2 ^ 2) (R a.val) + symSix C D (a.val 2 ^ 2) (R a.val) := by
    rw [← h₄, ← h₆, ← Finset.sum_add_distrib]
    exact Finset.sum_pos (fun i _ => outer _ (support a i ha)) Finset.univ_nonempty
  refine ⟨A, B, C, D, ?_, ?_⟩
  · intro t ht ht'
    let a := unit (Real.sqrt (1 - t)) 0 (Real.sqrt t) (by
      rw [Real.sq_sqrt (sub_nonneg.mpr ht'), Real.sq_sqrt ht]
      ring)
    have hz : a.val 2 ^ 2 = t := Real.sq_sqrt ht
    have hy : a.val 1 = 0 := rfl
    have hR : R a.val = (1 - t) ^ 2 := by simp [R_apply, hz, hy]
    simpa only [hz, hR] using pos a (Or.inl (show a.val 0 * a.val 1 = 0 by rw [hy, mul_zero]))
  · have hsq := Real.sq_sqrt (show 0 ≤ (1 - s) / 2 by linarith)
    let a := unit (Real.sqrt ((1 - s) / 2)) (Real.sqrt ((1 - s) / 2)) (Real.sqrt s)
      (by rw [hsq, Real.sq_sqrt hs]; ring)
    have hz : a.val 2 ^ 2 = s := Real.sq_sqrt hs
    have hR : R a.val = -((1 - s) ^ 2) := by
      rw [R_apply, hz, show a.val 0 ^ 2 = (1 - s) / 2 from hsq,
        show a.val 1 ^ 2 = (1 - s) / 2 from hsq]
      ring
    simpa only [hz, hR] using pos a (Or.inr hz)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
