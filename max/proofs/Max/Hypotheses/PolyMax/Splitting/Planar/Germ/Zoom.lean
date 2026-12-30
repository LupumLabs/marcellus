import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Orders
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Taylor

/-! # Weighted limits under integer scaling

The scaling parameter and both coordinates can vary together along
any filter. After division only terms of exactly the target degree
contribute to the limit, including the possible Taylor remainder.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {α : Type*} {l : Filter α} {t X Y : α → ℝ} {x y : ℝ}
variable {u v d i j n : ℕ} {F : ℝ × ℝ → ℝ}

theorem shrink (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (hu : 0 < u) :
    Tendsto (fun z => t z ^ u * X z) l (𝓝 0) := by
  simpa [zero_pow hu.ne'] using! (((ht.mono_right nhdsWithin_le_nhds).pow u).mul hx)

theorem pair_shrink (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun z => (t z ^ u * X z,t z ^ v * Y z)) l (𝓝 0) :=
  (shrink ht hx hu).prodMk_nhds (shrink ht hy hv)

theorem power_limit (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (le : d ≤ n) :
    Tendsto (fun z => t z ^ n * X z / t z ^ d) l (𝓝 (if n = d then x else 0)) := by
  have limit := ((ht.mono_right nhdsWithin_le_nhds).pow (n-d)).mul hx
  have eq : (0:ℝ) ^ (n-d) * x = if n = d then x else 0 := by
    split
    · subst n; simp
    · rw [zero_pow (by omega),zero_mul]
  rw [eq] at limit
  apply limit.congr'
  filter_upwards [ht.eventually self_mem_nhdsWithin] with z hz
  change 0 < t z at hz
  rw [pow_sub₀ _ hz.ne' le,div_eq_mul_inv,mul_right_comm]

theorem coefficient_limit (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hv : 0 < v) {f g : ℝ → ℝ}
    (factor : ∀ᶠ y in 𝓝 0, f y = y ^ j * g y) (cont : ContinuousAt g 0)
    (le : d ≤ u*i + v*j) :
    Tendsto (fun z => f (t z ^ v * Y z) * (t z ^ u * X z)^i / t z ^ d) l
      (𝓝 (if u*i + v*j = d then g 0 * x^i * y^j else 0)) := by
  have lim := shrink ht hy hv
  have c := ((cont.tendsto.comp lim).mul (hx.pow i)).mul (hy.pow j)
  apply (power_limit ht c le).congr'
  filter_upwards [lim.eventually factor] with z h
  simp only [Function.comp_apply,h,pow_add,pow_mul,mul_pow]
  ring

theorem Above.limit {f : ℝ → ℝ} (a : Above f (u*i) v d) (an : AnalyticAt ℝ f 0)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hv : 0 < v) :
    Tendsto (fun z => f (t z ^ v * Y z) * (t z ^ u * X z)^i / t z ^ d) l (𝓝 0) := by
  obtain ⟨j,lt,ord⟩ := a
  obtain ⟨g,c,eq⟩ := (natCast_le_analyticOrderAt an).mp ord
  simp only [sub_zero,smul_eq_mul] at eq
  simpa only [if_neg lt.ne'] using coefficient_limit ht hx hy hv eq c.continuousAt lt.le

theorem zoom (an : AnalyticAt ℝ F 0) (ht : Tendsto t l (𝓝[>] 0))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) (hu : 0 < u) (hv : 0 < v)
    (le : d ≤ u*n) (c : ℕ → ℝ)
    (terms : ∀ i < n, Tendsto (fun z => coef F i (t z ^ v * Y z) *
      (t z ^ u * X z)^i / t z ^ d) l (𝓝 (c i))) :
    Tendsto (fun z => F (t z ^ u * X z,t z ^ v * Y z) / t z ^ d) l
      (𝓝 ((∑ i ∈ Finset.range n, c i) + if u*n = d then coef F n 0 * x^n else 0)) := by
  obtain ⟨R,lim,eq⟩ := expansion an n
  have both := pair_shrink ht hx hy hu hv
  have rest := power_limit ht ((lim.comp both).mul (hx.pow n)) le
  have total := tendsto_finsetSum (f := fun i z => coef F i (t z ^ v * Y z) *
    (t z ^ u * X z)^i / t z ^ d) (a := c) (Finset.range n)
    fun i hi => terms i (Finset.mem_range.mp hi)
  apply (total.add rest).congr'
  filter_upwards [both.eventually eq] with z h
  simp only [Function.comp_apply,h,add_div,Finset.sum_div,pow_mul,mul_pow]
  ring

end
end Max.Hypotheses.PolyMax.Germ
