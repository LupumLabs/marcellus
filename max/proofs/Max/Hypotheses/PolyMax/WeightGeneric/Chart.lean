import Max.Hypotheses.Electrostatics.CoulombDerivative
import Max.Hypotheses.Electrostatics.SevenPhysical

/-! # A single weight chart for the equilibrium incidence set

The total mass and first moment below refer to the inverse-cube weights.
A linear section of the first moment on the zero-mass subspace lets us
store the observation point in the first moment itself. Decoding recovers
the physical charges up to a linear correction in the field. No division
by the total mass is involved.
-/

namespace Max.Hypotheses.PolyMax.WeightChart

open Electrostatics Electrostatics.SevenSystem Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def mass (p : ι → V) : (ι → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ V).comp (LinearMap.toContinuousLinearMap (moments p))

def point (p : ι → V) : (ι → ℝ) →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ ℝ V).comp (LinearMap.toContinuousLinearMap (moments p))

variable {p : ι → V} {q : ι → ℝ} {x : V} {L : V →L[ℝ] (ι → ℝ)}

theorem section_exists [FiniteDimensional ℝ V] (span : affineSpan ℝ (Set.range p) = ⊤) :
    ∃ L : V →L[ℝ] (ι → ℝ), ∀ v, mass p (L v) = 0 ∧ point p (L v) = v := by
  obtain ⟨_, k, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  obtain ⟨g, hg⟩ := (moments p).exists_rightInverse_of_surjective (range_moments span k)
  refine ⟨LinearMap.toContinuousLinearMap (g.comp (LinearMap.inr ℝ ℝ V)), fun v => ?_⟩
  have h : moments p (g (0, v)) = (0, v) := LinearMap.congr_fun hg (0, v)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

def cubes (p : ι → V) (x : V) : ι → ℝ := fun i => dist x (p i) ^ 3

def encode (p : ι → V) (L : V →L[ℝ] (ι → ℝ)) (q : ι → ℝ) (x : V) : ι → ℝ :=
  weight p q x + L (x - point p (weight p q x))

def decode (p : ι → V) (L : V →L[ℝ] (ι → ℝ)) (u : ι → ℝ) : ι → ℝ :=
  cubes p (point p u) * (u + L (mass p u • point p u - point p u))

variable (hL : ∀ v, mass p (L v) = 0 ∧ point p (L v) = v)
include hL

theorem point_encode (q : ι → ℝ) (x : V) : point p (encode p L q x) = x := by
  rw [encode, map_add, (hL _).2, add_sub_cancel]

theorem decode_encode (q : ι → ℝ) (away : ∀ i, x ≠ p i) :
    decode p L (encode p L q x) = q + cubes p x * L (field p q x) := by
  have h : mass p (encode p L q x) = mass p (weight p q x) := by
    rw [encode, map_add, (hL _).1, add_zero]
  have f : field p q x = mass p (weight p q x) • x - point p (weight p q x) :=
    field_eq p q x
  have hw : cubes p x * weight p q x = q := by
    ext i
    exact mul_div_cancel₀ _ (pow_ne_zero 3 (dist_ne_zero.mpr (away i)))
  rw [decode, point_encode hL, h, encode, add_assoc, ← map_add, f,
    show x - point p (weight p q x) + (mass p (weight p q x) • x - x) =
      mass p (weight p q x) • x - point p (weight p q x) by abel, mul_add, hw]

theorem decode_at_root (hx : Equilibrium p q x) : decode p L (encode p L q x) = q := by
  rw [decode_encode hL q hx.1, hx.2, map_zero, mul_zero, add_zero]

omit hL [Fintype ι] in
private theorem diff_cubes (away : ∀ i, x ≠ p i) : DifferentiableAt ℝ (cubes p) x :=
  differentiableAt_pi.mpr fun i =>
    (differentiableAt_id.dist ℝ (differentiableAt_const (p i)) (away i)).pow 3

omit hL in
private theorem diff_encode (q : ι → ℝ) (L : V →L[ℝ] (ι → ℝ)) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (encode p L q) x := by
  have hw : DifferentiableAt ℝ (weight p q) x := by
    refine differentiableAt_pi.mpr fun i => ?_
    simp only [weight, div_eq_mul_inv]
    exact (differentiableAt_const (q i)).fun_mul
      ((differentiableAt_pi.mp (diff_cubes away) i).inv
        (pow_ne_zero 3 (dist_ne_zero.mpr (away i))))
  exact hw.fun_add (L.differentiableAt.comp x
    (differentiableAt_id.fun_sub ((point p).differentiableAt.comp x hw)))

theorem diff_decode (q : ι → ℝ) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (decode p L) (encode p L q x) := by
  have hc := diff_cubes (p := p) (x := point p (encode p L q x)) (by rwa [point_encode hL])
  have hp := (point p).differentiableAt (x := encode p L q x)
  exact (hc.comp _ hp).fun_mul (differentiableAt_id.fun_add (L.differentiableAt.comp _
    (((mass p).differentiableAt.fun_smul hp).fun_sub hp)))

/-- The entire spatial kernel lifts to the kernel of the weight map's derivative. -/
theorem derivative_at_root (hx : Equilibrium p q x) (v : V) :
    fderiv ℝ (decode p L) (encode p L q x) (fderiv ℝ (encode p L q) x v) =
      cubes p x * L (fderiv ℝ (field p q) x v) := by
  have eq : decode p L ∘ encode p L q =ᶠ[𝓝 x]
      fun y => q + cubes p y * (L ∘ field p q) y := by
    have ha : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1 i)
    exact ha.mono fun _ h => decode_encode hL q h
  have hf := (hasStrictFDerivAt_field (q := q) hx.1).hasFDerivAt.differentiableAt
  have he := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (diff_decode hL q hx.1) (diff_encode q L hx.1),
    fderiv_const_add, fderiv_fun_mul (diff_cubes hx.1) (L.differentiableAt.comp x hf),
    Function.comp_apply, hx.2, map_zero, zero_smul, add_zero,
    fderiv_comp x L.differentiableAt hf, L.fderiv] at he
  exact DFunLike.congr_fun he v

theorem nondegenerate [FiniteDimensional ℝ V] (hx : Equilibrium p q x)
    (inj : Function.Injective (fderiv ℝ (decode p L) (encode p L q x))) :
    Nondegenerate p q x := by
  have hleft : point p ∘ encode p L q = id := funext (point_encode hL q)
  have h := fderiv_comp x (point p).differentiableAt (diff_encode q L hx.1)
  rw [hleft, fderiv_id, ContinuousLinearMap.fderiv] at h
  have lift (v : V) : v = point p (fderiv ℝ (encode p L q) x v) :=
    DFunLike.congr_fun h v
  have regular : Function.Injective (fderiv ℝ (field p q) x) := by
    intro u v huv
    have eq : fderiv ℝ (encode p L q) x u = fderiv ℝ (encode p L q) x v := by
      apply inj
      rw [derivative_at_root hL hx, derivative_at_root hL hx, huv]
    exact (lift u).trans ((congrArg (point p) eq).trans (lift v).symm)
  exact ⟨hx, regular, LinearMap.injective_iff_surjective.mp regular⟩

end
end Max.Hypotheses.PolyMax.WeightChart
