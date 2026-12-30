import Max.Hypotheses.PolyMax.Meridian.Signs.Parity
import Max.Hypotheses.PolyMax.Meridian.Orders.Data

/-! # The charge signs on adjacent poles

Between two consecutive poles the real scalar field is analytic.
Each pole has opposite one-sided signs, fixed by its charge. Every
intervening zero has the spatial order recorded by the meridian.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Axial Finset Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

namespace Signs

variable {n : ℕ} {a q : Fin n → ℝ}

private theorem cancel {d : ℝ} (ne : d ≠ 0) : d * |d| * kernel 2 d = 1 := by
  rw [kernel_of_even (by decide : Even 2), ← mul_div_assoc, div_eq_one_iff_eq
    (pow_ne_zero _ (abs_ne_zero.mpr ne)), mul_right_comm, ← sq, ← sq_abs, pow_succ |d| 2]

theorem pole (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0) (i : Fin n) :
    (∀ᶠ t in 𝓝[>] (a i), 0 < q i * reciprocalSum univ a q 2 t) ∧
    (∀ᶠ t in 𝓝[<] (a i), 0 < -q i * reciprocalSum univ a q 2 t) := by
  let f := reciprocalSum (univ.erase i) a q 2
  let d := fun t => (t-a i) * |t-a i|
  have hf : ContinuousAt f (a i) :=
    (analytic_sum (fun j hj => ha.ne (mem_erase.mp hj).1.symm) q 2).continuousAt
  have hd : Continuous d := by unfold d; fun_prop
  have near : ∀ᶠ t in 𝓝 (a i), 0 < q i * (q i + d t * f t) :=
    continuousAt_const.eventually_lt (continuousAt_const.mul
      (continuousAt_const.add (hd.continuousAt.mul hf))) (by simpa [d] using mul_self_pos.mpr (nz i))
  have eq {t : ℝ} (ne : t ≠ a i) : q i + d t * f t = d t * reciprocalSum univ a q 2 t := by
    rw [reciprocalSum, ← add_sum_erase _ _ (mem_univ i), mul_add, mul_left_comm,
      show d t * kernel 2 (t-a i) = 1 from cancel (sub_ne_zero.mpr ne), mul_one]
    rfl
  constructor
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h (lt : a i < t)
    rw [eq lt.ne', mul_left_comm] at h
    exact pos_of_mul_pos_right h (mul_nonneg (sub_pos.mpr lt).le (abs_nonneg _))
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h (lt : t < a i)
    rw [eq lt.ne, mul_left_comm] at h
    have neg : d t < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr lt)
      (abs_pos.mpr (sub_ne_zero.mpr lt.ne))
    rw [neg_mul, neg_pos]
    exact ((mul_pos_iff.mp h).resolve_left (fun he => neg.not_ge he.1.le)).2

private theorem point_eq (t : ℝ) : Orders.embed ↑t = point 0 (axis 1) t := by
  rw [Orders.embed_real]
  ext j
  fin_cases j <;> simp [axis,point]

private theorem unit : axis 1 ≠ 0 := fun h => one_ne_zero (congrArg (fun x : Space => x 0) h)

private theorem sites (a : Fin n → ℝ) (i : Fin n) :
    (axis ∘ a) i = point 0 (axis 1) (a i) := by rw [← point_eq,Orders.embed_real]; rfl

theorem real_iff (S : Orders a q) (t : ℝ) : (t : ℂ) ∈ S.roots ↔
    (∀ i, t ≠ a i) ∧ reciprocalSum univ a q 2 t = 0 := by
  rw [S.mem_iff, point_eq, Axial.equilibrium_iff (sites a) unit]

theorem real_order (S : Orders a q) {t : ℝ} (ht : (t : ℂ) ∈ S.roots) :
    analyticOrderAt (reciprocalSum univ a q 2) t = (S.order t : ℕ∞) := by
  rw [Axial.order_eq_iff (sites a) unit ((real_iff S t).mp ht).1]
  simpa only [point_eq] using S.first ht

end Signs

namespace Orders

variable {n : ℕ} {a q : Fin (n+1) → ℝ}

/-- Sum of spatial orders on the open axial gap indexed by i. -/
def gapOrder (S : Orders a q) (i : Fin n) : ℕ :=
  ∑ z ∈ S.roots with z.im = 0 ∧ z.re ∈ Set.Ioo (a i.castSucc) (a i.succ), S.order z

theorem gap_sign (S : Orders a q) (ha : StrictMono a) (nz : ∀ i, q i ≠ 0) (i : Fin n) :
    q i.castSucc * q i.succ * (-1 : ℝ)^(S.gapOrder i) < 0 := by
  let I := Set.Ioo (a i.castSucc) (a i.succ)
  let T := S.roots.filter fun z => z.im = 0 ∧ z.re ∈ I
  have away (t : ℝ) (ht : t ∈ I) (j) : t ≠ a j := by
    intro e
    subst t
    have lo : (i : ℕ) < j.val := ha.lt_iff_lt.mp ht.1
    have hi : j.val < (i : ℕ)+1 := ha.lt_iff_lt.mp ht.2
    omega
  have inj : Set.InjOn Complex.re T := fun _ hx _ hy eq =>
    Complex.ext eq ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
  have cover (t : ℝ) (ht : t ∈ I) (zero : reciprocalSum univ a q 2 t = 0) :
      ∃ z ∈ T, z.re = t := ⟨t,mem_filter.mpr ⟨(Signs.real_iff S t).mpr ⟨away t ht,zero⟩,rfl,ht⟩,rfl⟩
  have order (z : ℂ) (hz : z ∈ T) :
      analyticOrderAt (reciprocalSum univ a q 2) z.re = (S.order z : ℕ∞) := by
    obtain ⟨t,rfl⟩ : ∃ t : ℝ, z = t := ⟨z.re, Complex.ext rfl (mem_filter.mp hz).2.1⟩
    exact Signs.real_order S (mem_filter.mp hz).1
  have parity := Signs.parity T Complex.re S.order (ha Fin.castSucc_lt_succ)
    (fun t ht => analytic_sum (fun j _ => away t ht j) q 2) inj
    (fun _ hz => (mem_filter.mp hz).2.2) cover order
    (Signs.pole ha.injective nz i.castSucc).1 (Signs.pole ha.injective nz i.succ).2
  rw [mul_neg,neg_mul,neg_pos] at parity
  exact parity

end Orders
end
end Max.Hypotheses.PolyMax.Meridian
