import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A critical value as a root of a small integer polynomial

A relation between a function and its gradient may vanish identically
at gradient zero. Approach along every ray, divide by the lowest power
of the scale and take the limit. Each coefficient in the direction
variables then gives a univariate relation with the original coefficients.
-/

namespace Max.Hypotheses.PolyMax.Height.Peak

open MvPolynomial Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι]

abbrev Exponent (ι : Type) := Option ι →₀ ℕ

def ray (a : ι → ℝ) (t y : ℝ) (i : Option ι) : ℝ :=
  i.elim y (fun j => t * a j)

def projection (e : Exponent ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e (some i)

@[simp] theorem projection_apply (e : Exponent ι) (i : ι) : projection e i = e (some i) := rfl

def order (e : Exponent ι) := ∑ i, projection e i

variable {Q : Poly (Option ι)} {y : ℝ}

private def term (Q : Poly (Option ι)) (a : ι → ℝ) (y : ℝ) (e : Exponent ι) :=
  ((Q.coeff e : ℤ) : ℝ) * y^(e none) * ∏ i, a i ^ projection e i

private theorem expand (Q : Poly (Option ι)) (a : ι → ℝ) (t y : ℝ) :
    value Q (ray a t y) = ∑ e ∈ Q.support, term Q a y e * t^order e := by
  conv => lhs; rw [Q.as_sum]
  rw [value_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [value_monomial,Fintype.prod_option]
  simp only [ray,Option.elim_none,Option.elim_some,mul_pow,prod_mul_distrib,
    term,order,projection_apply,prod_pow_eq_pow_sum]
  ring

private theorem limit (a : ι → ℝ) {z : ℝ → ℝ} (lim : Tendsto z (𝓝[>] 0) (𝓝 y))
    (zero : ∀ᶠ t in 𝓝[>] (0:ℝ), value Q (ray a t (z t)) = 0)
    {d : ℕ} (low : ∀ e ∈ Q.support, d ≤ order e) :
    ∑ e ∈ Q.support, term Q a y e * 0^(order e-d) = 0 := by
  let f (e : Exponent ι) (t : ℝ) := term Q a (z t) e * t^(order e-d)
  have lim0 : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun t => ∑ e ∈ Q.support, f e t) (𝓝[>] 0)
      (𝓝 (∑ e ∈ Q.support, term Q a y e * 0^(order e-d))) :=
    tendsto_finsetSum _ fun e _ =>
      ((tendsto_const_nhds.mul (lim.pow _)).mul tendsto_const_nhds).mul (lim0.pow _)
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ e ∈ Q.support, f e t = 0 := by
    filter_upwards [zero,self_mem_nhdsWithin] with t ht pos
    apply mul_right_cancel₀ (pow_ne_zero d (show 0 < t from pos).ne')
    rw [zero_mul,← ht,expand,sum_mul]
    exact sum_congr rfl fun e he => by
      dsimp only [f]
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel (low e he)]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (hz.mono fun _ eq => eq.symm))

/-- The relation holds along all gradient directions. The value
coordinate only has to converge, and may depend on the direction. -/
def Along (Q : Poly (Option ι)) (y : ℝ) : Prop :=
  ∀ a : ι → ℝ, ∃ z : ℝ → ℝ, Tendsto z (𝓝[>] 0) (𝓝 y) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), value Q (ray a t (z t)) = 0

private def initial (Q : Poly (Option ι)) (y : ℝ) (d : ℕ) : MvPolynomial ι ℝ :=
  ∑ e ∈ Q.support, monomial (projection e)
    (((Q.coeff e : ℤ) : ℝ) * y^(e none) * 0^(order e-d))

private theorem initial_eq_zero (h : Along Q y)
    {d : ℕ} (low : ∀ e ∈ Q.support, d ≤ order e) : initial Q y d = 0 := by
  refine MvPolynomial.funext fun a => ?_
  obtain ⟨z,lim,zero⟩ := h a
  rw [initial,map_sum,map_zero]
  refine Eq.trans ?_ (limit a lim zero low)
  refine sum_congr rfl fun e _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),term]
  ring

/-- In one nonempty row of the support, all powers of the value are
distinct, their coefficients are unchanged, and the row vanishes. -/
theorem row (nz : Q ≠ 0) (h : Along Q y) :
    ∃ S : Finset (Exponent ι), S.Nonempty ∧ S ⊆ Q.support ∧
      Set.InjOn (fun e => e none) (S : Set (Exponent ι)) ∧
      ∑ e ∈ S, ((Q.coeff e : ℤ) : ℝ) * y^(e none) = 0 := by
  classical
  obtain ⟨u,hu,low⟩ := Q.support.exists_min_image order (support_nonempty.mpr nz)
  refine ⟨Q.support.filter (fun e => projection e = projection u),
    ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩,filter_subset ..,?_,?_⟩
  · intro e he f hf eq
    have same := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    ext i
    cases i with
    | none => exact eq
    | some j => exact DFunLike.congr_fun same j
  have rel := congrArg (coeff (projection u)) (initial_eq_zero h low)
  rw [initial,coeff_sum,coeff_zero] at rel
  rw [sum_filter]
  refine Eq.trans ?_ rel
  refine sum_congr rfl fun e _ => ?_
  rw [coeff_monomial]
  split
  · rename_i he
    have eq : order e = order u := by simp only [order,he]
    rw [eq,tsub_self,pow_zero,mul_one]
  rfl

end
end Max.Hypotheses.PolyMax.Height.Peak
