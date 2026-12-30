import Max.Hypotheses.PolyMax.Height.Quadratic.Dependence
import Max.Hypotheses.PolyMax.Height.Peak.Lower
import Max.Hypotheses.PolyMax.Height.Derivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Size of a nonzero polynomial observable at a regular real root

The small integer relation for one excess output can vanish identically
on the zero fiber. A local section through the desired root supplies
every output ray needed by the critical-value argument. One additional
equation t S = 1 allows the observable to include reciprocal powers of S
with degree and coefficient costs independent of the value S at the root.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Floor

open Height Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {G : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}

/-- A local solution through x for all sufficiently small right hand sides. -/
def Section (G : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Prop :=
  ∃ g : (ι → ℝ) → ι → ℝ, Tendsto g (𝓝 0) (𝓝 x) ∧ ∀ᶠ y in 𝓝 0, G (g y) = y

theorem solve (smooth : ContDiffAt ℝ 1 G x) (zero : G x = 0)
    (inj : Function.Injective (fderiv ℝ G x)) : Section G x := by
  let T := fderiv ℝ G x
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have der : HasFDerivAt G (e : _ →L[ℝ] _) x :=
    (smooth.differentiableAt one_ne_zero).hasFDerivAt
  have strict := smooth.hasStrictFDerivAt' der one_ne_zero
  let g := smooth.localInverse der one_ne_zero
  have lim : Tendsto g (𝓝 (G x)) (𝓝 (g (G x))) := strict.localInverse_continuousAt
  have eq : g (G x) = x := strict.localInverse_apply_image
  rw [eq, zero] at lim
  exact ⟨g, lim, zero ▸ strict.eventually_right_inverse⟩

def adjoin (t : ℝ) (x : ι → ℝ) (i : Option ι) := i.elim t x

def augmented (G : (ι → ℝ) → ι → ℝ) (S : (ι → ℝ) → ℝ) (z : Option ι → ℝ) :
    Option ι → ℝ := adjoin (z none * S (z ∘ some) - 1) (G (z ∘ some))

omit [Fintype ι] in
theorem extend (inv : Section G x) {S : (ι → ℝ) → ℝ}
    (cont : ContinuousAt S x) (nz : S x ≠ 0) :
    Section (augmented G S) (adjoin (S x)⁻¹ x) := by
  obtain ⟨g, lim, right⟩ := inv
  let v (y : Option ι → ℝ) := y ∘ some
  let z (y : Option ι → ℝ) := g (v y)
  let t (y : Option ι → ℝ) := (y none + 1) / S (z y)
  have proj : Tendsto v (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => (continuous_apply (some i)).tendsto _
  have zlim : Tendsto z (𝓝 0) (𝓝 x) := lim.comp proj
  have slim := cont.tendsto.comp zlim
  have one : Tendsto (fun y : Option ι → ℝ => y none + 1) (𝓝 0) (𝓝 1) := by
    simpa using! ((continuous_apply (A := fun _ : Option ι => ℝ) none).add
      (continuous_const (y := (1 : ℝ)))).tendsto 0
  have tlim : Tendsto t (𝓝 0) (𝓝 (S x)⁻¹) := by
    rw [← one_div]
    exact one.div slim nz
  refine ⟨fun y => adjoin (t y) (z y), tendsto_pi_nhds.mpr ?_, ?_⟩
  · rintro (_ | i)
    · exact tlim
    exact tendsto_pi_nhds.mp zlim i
  filter_upwards [proj.eventually right, slim.eventually_ne nz] with y hy ne
  funext i
  cases i with
  | none =>
    change (y none + 1) / S (z y) * S (z y) - 1 = y none
    change S (z y) ≠ 0 at ne
    rw [div_mul_cancel₀ _ ne, add_sub_cancel_right]
  | some i => exact congrFun hy i

/-- Bit cost of the excess-output relation in dimension m. -/
def cost (m d b : ℕ) := (b + 3) * Quadratic.width m d ^ 2

theorem lower {P : Option ι → Poly ι} {d b : ℕ}
    (deg : ∀ i, (P i).totalDegree ≤ d) (size : ∀ i, weight (P i) ≤ 2 ^ b)
    (inv : Section G x) (eq : ∀ y i, value (P (some i)) y = G y i)
    (nz : value (P none) x ≠ 0) :
    1 ≤ (2 : ℝ) ^ cost (Fintype.card ι) d b * |value (P none) x| := by
  obtain ⟨Q, nonzero, bound, rel⟩ := Quadratic.dependence deg size
  obtain ⟨g, lim, right⟩ := inv
  refine (Peak.lower nonzero nz ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (abs_nonneg _))
  intro a
  have ray : Tendsto (fun t : ℝ => t • a) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (continuous_id.smul (continuous_const (y := a))).tendsto (0 : ℝ)
  refine ⟨fun t => value (P none) (g (t • a)),
    (differentiable_value _).continuous.continuousAt.tendsto.comp (lim.comp ray), ?_⟩
  filter_upwards [ray.eventually right] with t ht
  refine Eq.trans ?_ (rel (g (t • a)))
  apply congrArg (value Q)
  funext i
  cases i with
  | none => rfl
  | some i => rw [eq, ht]; rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Floor
