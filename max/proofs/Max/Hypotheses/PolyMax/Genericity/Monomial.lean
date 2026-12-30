import Max.Hypotheses.PolyMax.Genericity.Analytic
import Max.Hypotheses.PolyMax.Genericity.Basic
import Max.Hypotheses.PolyMax.Genericity.Product
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Independence of the field magnitude and pole distances

After clearing the fourth-order poles in the squared field, the result
has order zero at every site. This detects all the distance exponents in
a putative identity. The remaining factor is nonconstant for two or more sites.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology MeasureTheory Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}

theorem distanceMonomial_ne_zero {x : Space} (hx : ∀ i, x ≠ p i) (a : ι → ℕ) :
    distanceMonomial p a x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (dist_ne_zero.mpr (hx i))

private theorem order_le {z : Space} {u v : Space → ℝ} {a b : ℕ} {U V : ℝ}
    (hu : Tendsto u (𝓝[≠] z) (𝓝 U)) (hv : Tendsto v (𝓝[≠] z) (𝓝 V)) (nz : V ≠ 0)
    (eq : ∀ᶠ x in 𝓝[≠] z, u x * dist x z ^ a = v x * dist x z ^ b) : a ≤ b := by
  by_contra! lt
  have d : Tendsto (fun x => dist x z) (𝓝[≠] z) (𝓝 0) := by
    simpa using ((continuous_id.dist continuous_const).continuousWithinAt
      (s := {z}ᶜ) (x := z) : ContinuousWithinAt (fun x => dist x z) {z}ᶜ z).tendsto
  have h : (fun x => u x * dist x z ^ (a - b)) =ᶠ[𝓝[≠] z] v := by
    filter_upwards [eq, self_mem_nhdsWithin] with x hx ne
    apply mul_right_cancel₀ (pow_ne_zero b (dist_ne_zero.mpr (show x ≠ z from ne)))
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel lt.le, hx]
  have lim := tendsto_nhds_unique_of_eventuallyEq (hu.mul (d.pow (a - b))) hv h
  rw [zero_pow (Nat.sub_pos_of_lt lt).ne', mul_zero] at lim
  exact nz lim.symm

private theorem monomial_unit [DecidableEq ι] (hp : Function.Injective p) (a : ι → ℕ) (i : ι) :
    ∃ c ≠ 0, Tendsto (fun x => ∏ j ∈ univ.erase i, dist x (p j) ^ a j)
      (𝓝[≠] p i) (𝓝 c) := by
  refine ⟨∏ j ∈ univ.erase i, dist (p i) (p j) ^ a j, prod_ne_zero_iff.mpr ?_, ?_⟩
  · exact fun j hj => pow_ne_zero _ (dist_ne_zero.mpr (hp.ne (mem_erase.mp hj).1.symm))
  apply tendsto_finsetProd (f := fun j x => dist x (p j) ^ a j)
  intro j _
  exact ((continuous_id.dist continuous_const).pow _).continuousWithinAt.tendsto

private def cleared (p : ι → Space) (q : ι → ℝ) (x : Space) : ℝ :=
  ‖field p q x‖ ^ 2 * distanceMonomial p (fun _ => 4) x

private theorem cleared_unit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : ι) :
    ∃ c ≠ 0, Tendsto (cleared p q) (𝓝[≠] p i) (𝓝 c) := by
  classical
  obtain ⟨v,nv,lim⟩ := monomial_unit hp (fun _ => 4) i
  refine ⟨_,mul_ne_zero (pow_ne_zero 2 (hq i)) nv, ((tendsto_pole_factor hp q i).mul lim).congr ?_⟩
  intro x
  simp only [cleared, distanceMonomial, mul_assoc, mul_prod_erase univ (fun j => dist x (p j) ^ 4) (mem_univ i)]

private theorem orders_eq (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {m : ℕ} {a b : ι → ℕ} {C : ℝ} (hc : C ≠ 0)
    (eq : ∀ x, (∀ i, x ≠ p i) →
      cleared p q x ^ m * distanceMonomial p a x = C * distanceMonomial p b x) : a = b := by
  classical
  funext i
  obtain ⟨u,nu,hu⟩ := monomial_unit hp a i
  obtain ⟨v,nv,hv⟩ := monomial_unit hp b i
  obtain ⟨w,nw,hw⟩ := cleared_unit hp hq i
  have h : ∀ᶠ x in 𝓝[≠] p i,
      (cleared p q x ^ m * ∏ j ∈ univ.erase i, dist x (p j) ^ a j) * dist x (p i) ^ a i =
      (C * ∏ j ∈ univ.erase i, dist x (p j) ^ b j) * dist x (p i) ^ b i := by
    filter_upwards [eventually_off_poles hp i] with x hx
    rw [mul_assoc, mul_assoc C, prod_erase_mul _ _ (mem_univ i), prod_erase_mul _ _ (mem_univ i)]
    exact eq x hx
  have left := (hw.pow m).mul hu
  have right := (tendsto_const_nhds (x := C)).mul hv
  exact le_antisymm (order_le left right (mul_ne_zero hc nv) h)
    (order_le right left (mul_ne_zero (pow_ne_zero _ nw) nu) (h.mono fun _ e => e.symm))

private theorem analytic_monomial {x : Space} (away : ∀ i, x ≠ p i) (a : ι → ℕ) :
    AnalyticAt ℝ (distanceMonomial p a) x := by
  classical
  have h (s : Finset ι) : AnalyticAt ℝ (fun y => ∏ i ∈ s, dist y (p i) ^ a i) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜 := ℝ) (x := x) (v := (1 : ℝ)))
    | @insert i s hi ih =>
      simp only [prod_insert hi]
      apply AnalyticAt.mul _ ih
      exact ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow _).analyticAt
  exact h univ

variable [Nontrivial ι]

private theorem identity (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {m : ℕ} {a b : ι → ℕ} {C : ℝ}
    (eq : ∀ x, (∀ i, x ≠ p i) →
      cleared p q x ^ m * distanceMonomial p a x = C * distanceMonomial p b x) :
    m = 0 ∧ a = b := by
  obtain ⟨x,hx,nz⟩ := regularized_product_nonconstant hp hq 0
  have hc : C ≠ 0 := by
    have ne := mul_ne_zero (pow_ne_zero m nz) (distanceMonomial_ne_zero hx a)
    intro e
    exact ne ((eq x hx).trans (by rw [e, zero_mul]))
  have ab := orders_eq hp hq hc eq
  subst b
  refine ⟨?_,rfl⟩
  by_contra ne
  have constant (y : Space) (hy : ∀ i, y ≠ p i) : cleared p q y ^ m = C :=
    mul_right_cancel₀ (distanceMonomial_ne_zero hy a) (eq y hy)
  have nn (z : Space) : 0 ≤ cleared p q z :=
    mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => pow_nonneg dist_nonneg _)
  obtain ⟨y,hy,diff⟩ := regularized_product_nonconstant hp hq (cleared p q x)
  exact diff ((pow_left_inj₀ (nn y) (nn x) ne).mp ((constant y hy).trans (constant x hx).symm))

/-- The squared field with its poles cleared adds an independent factor
to the distance monomials. The exceptional set may depend on the constant. -/
theorem ae_cleared_independent (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (m : ℕ) (a b : ι → ℕ) (C : ℝ) :
    ∀ᵐ x ∂volume, (‖field p q x‖ ^ 2 * distanceMonomial p (fun _ => 4) x) ^ m *
      distanceMonomial p a x = C * distanceMonomial p b x → m = 0 ∧ a = b := by
  by_cases trivialCase : m = 0 ∧ a = b
  · exact Eventually.of_forall fun _ _ => trivialCase
  let f (x : Space) := cleared p q x ^ m * distanceMonomial p a x - C * distanceMonomial p b x
  have analytic (x : Space) (hx : x ∉ Set.range p) : AnalyticAt ℝ f x := by
    have away (i) : x ≠ p i := fun e => hx ⟨i,e.symm⟩
    have sq : AnalyticAt ℝ (fun y => ‖field p q y‖ ^ 2) x :=
      ((analyticAt_field away q).contDiffAt.norm_sq ℝ).analyticAt
    exact ((((sq.mul (analytic_monomial away _)).pow m).mul (analytic_monomial away a)).sub
      (analyticAt_const.mul (analytic_monomial away b)))
  have witness : ∃ x ∉ Set.range p, f x ≠ 0 := by
    by_contra! all
    apply trivialCase
    apply identity hp hq (C := C)
    exact fun x hx => sub_eq_zero.mp (all x (by rintro ⟨i,rfl⟩; exact hx i rfl))
  obtain ⟨x,hx,nz⟩ := witness
  filter_upwards [ae_ne_zero_of_analytic (Set.finite_range p) analytic hx nz] with y hy h
  exact (hy (sub_eq_zero.mpr h)).elim

end
end Max.Hypotheses.PolyMax
