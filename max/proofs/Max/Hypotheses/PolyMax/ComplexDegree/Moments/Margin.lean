import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Edges
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Physical
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Phase

/-! # A positive comparison on one complex fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Electrostatics
open scoped Real

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {e : Equiv.Perm (Fin n)} {t : Fin n → ℝ}

private theorem mean_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ (a / b + b / a) / 2 := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

private def test (e : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (z : Point n) (i : Fin n) :=
  1 + (t i : ℂ) * edge e (radii z) i

private theorem major (ht : ∀ i ∈ s, 0 ≤ t i) (e : Equiv.Perm (Fin n)) {x : Space}
    (hx : Equilibrium p q x) :
    ∏ i ∈ s, (1 + t i) ≤ (∏ i ∈ s, test e t (physical p x) i).re := by
  let r (i) := ‖x - p i‖
  have pos (i) : 0 < r i := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1 i))
  let f (i) := (r (e i) / r (e (finRotate n i)) + r (e (finRotate n i)) / r (e i)) / 2
  have eq (i) (_ : i ∈ s) : test e t (physical p x) i = ↑(1 + t i * f i : ℝ) := by
    rw [test,radii_physical hx,edge]
    simp [f,r]
  rw [prod_congr rfl eq,← Complex.ofReal_prod,Complex.ofReal_re]
  refine prod_le_prod (fun i hi => add_nonneg zero_le_one (ht i hi)) fun i hi => ?_
  exact add_le_add_right (le_mul_of_one_le_right (ht i hi) (mean_one (pos _) (pos _))) _

/-- Nonnegative real parts on the whole fiber allow independent gains along the edges. -/
theorem path_bound (gp : General p) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (cut : s ≠ univ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (nonneg : ∀ z, system p (fun i => (q i : ℂ)) z = 0 →
      0 ≤ (∏ i ∈ s, (1 + (t i : ℂ) * edge e (radii z) i)).re) :
    ((positiveFiber p q).ncard : ℝ) * ∏ i ∈ s, (1 + t i) ≤ degree n := by
  let F (z : Point n) := ∏ i ∈ s, test e t z i
  have good := full_mem gp (bounded gp) full fun i => Complex.ofReal_ne_zero.mpr (hq i)
  have tr : trace (bounded gp) F (fun i => (q i : ℂ)) = degree n :=
    path_sum gp good e cut (fun i => (t i : ℂ))
  have van : negative (bounded gp) F (fun i => (q i : ℂ)) = 0 := by
    apply sum_eq_zero
    exact fun z hz => max_eq_left (neg_nonpos.mpr (nonneg z (((bounded gp).mem).mp hz).root))
  have bound := physical_mul_le (h := bounded gp) (F := F) full (fun _ => major ht e)
  simpa only [tr,van,add_zero,Complex.natCast_re] using bound

/-- Each lifted point contributes linear inequalities on the edge coefficients. -/
theorem path_margin (gp : General p) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (cut : s ≠ univ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (margin : ∀ z, system p (fun i => (q i : ℂ)) z = 0 → ∀ i ∈ s,
      ∑ j ∈ s, t j * |(edge e (radii z) j).im| ≤ π/2 * (1 + t i * (edge e (radii z) i).re)) :
    ((positiveFiber p q).ncard : ℝ) * ∏ i ∈ s, (1 + t i) ≤ degree n := by
  apply path_bound (e := e) gp hq full cut ht
  intro z hz
  refine re_prod_of_margin fun i hi => ?_
  simp only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,zero_add,Complex.add_re,Complex.one_re,Complex.mul_re,sub_zero]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (margin z hz i hi)
  exact fun j hj => by rw [abs_mul,abs_of_nonneg (ht j hj)]

/-- One common coefficient. A margin of one pays for a factor of two per edge. -/
theorem path_uniform (gp : General p) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (cut : s ≠ univ) {A : ℝ} (pos : 0 < A)
    (margin : ∀ z, system p (fun i => (q i : ℂ)) z = 0 → ∀ i ∈ s,
      ∑ j ∈ s, |(edge e (radii z) j).im| ≤ π/2 * (A + (edge e (radii z) i).re)) :
    ((positiveFiber p q).ncard : ℝ) * (1 + 1/A)^s.card ≤ degree n := by
  have ht (i : Fin n) (_ : i ∈ s) : 0 ≤ 1/A := by positivity
  rw [← prod_const]
  apply path_margin (e := e) gp hq full cut (t := fun _ => 1/A) ht
  intro z hz i hi
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (margin z hz i hi) (ht i hi)).trans_eq
  field_simp

theorem path_exp (gp : General p) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (cut : s ≠ univ) {A : ℝ} (pos : 0 < A)
    (margin : ∀ z, system p (fun i => (q i : ℂ)) z = 0 → ∀ i ∈ s,
      ∑ j ∈ s, |(edge e (radii z) j).im| ≤ π/2 * (A + (edge e (radii z) i).re)) :
    ((positiveFiber p q).ncard : ℝ) ≤ degree n * Real.exp (-(2 * s.card) / (1 + 2 * A)) := by
  have le : 2 / (1 + 2 * A) ≤ Real.log (1 + 1/A) := by
    refine le_trans (le_of_eq ?_) (Real.le_log_one_add_of_nonneg (show 0 ≤ 1/A by positivity))
    field_simp
  have cmp : Real.exp (2 * s.card / (1 + 2 * A)) ≤ (1 + 1/A)^s.card := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow]
    rw [mul_comm 2 (s.card : ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _)).trans
    (path_uniform gp hq full cut pos margin)

private def cost (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (w : Point n × Fin n) : ℝ :=
  max 0 (-(edge e (radii w.1) w.2).re) + ∑ j ∈ s, |(edge e (radii w.1) j).im|

/-- The maximum over lifts and retained edges, with baseline one even for an empty path. -/
def pathScale (gp : General p) (a : Fin n → ℂ) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) : ℝ :=
  (insert 1 ((((bounded gp).fiber a) ×ˢ s).image (cost e s))).max' (insert_nonempty ..)

theorem path_scale (gp : General p) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (cut : s ≠ univ) (e : Equiv.Perm (Fin n)) :
    let A := pathScale gp (fun i => (q i : ℂ)) e s
    1 ≤ A ∧
    ((positiveFiber p q).ncard : ℝ) * (1 + 1/A)^s.card ≤ degree n ∧
    ((positiveFiber p q).ncard : ℝ) ≤ degree n * Real.exp (-(2 * s.card) / (1 + 2 * A)) := by
  intro A
  have one : 1 ≤ A := le_max' _ _ (mem_insert_self ..)
  have pos : 0 < A := lt_of_lt_of_le zero_lt_one one
  have margin (z : Point n) (hz : system p (fun i => (q i : ℂ)) z = 0) (i) (hi : i ∈ s) :
      ∑ j ∈ s, |(edge e (radii z) j).im| ≤ π/2 * (A + (edge e (radii z) i).re) := by
    have member : z ∈ (bounded gp).fiber (fun i => (q i : ℂ)) :=
      (bounded gp).mem.mpr (full.simple z hz)
    have le : cost e s (z,i) ≤ A :=
      le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨member,hi⟩)))
    change max 0 (-(edge e (radii z) i).re) + _ ≤ A at le
    have bound : ∑ j ∈ s, |(edge e (radii z) j).im| ≤ A + (edge e (radii z) i).re :=
      by linarith only [le,le_max_right (0:ℝ) (-(edge e (radii z) i).re)]
    exact bound.trans (le_mul_of_one_le_left
      ((sum_nonneg fun _ _ => abs_nonneg _).trans bound) Real.one_le_pi_div_two)
  exact ⟨one,path_uniform gp hq full cut pos margin,path_exp gp hq full cut pos margin⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
