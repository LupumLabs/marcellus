import Mhd.Bridges.RankOneKypMomentBernsteinModel
import Mhd.Certificates.Bernstein

/-! Homogeneous bidegree (6,2) expansion of the shifted moment form. -/

namespace Mhd.RankOneKypMomentCover.Bernstein

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.Bernstein Mhd.Certificates.PositiveDefinite
open RankOneKypMomentRigidity.Continuation

private def grid : Poly 1 := linear 192000 192000

private def coord (a : Span) : Poly 1 := linear a.lo.val a.hi.val

private def gap (a : Span) : Poly 1 :=
  linear (7 * 192000 - 5 * (a.lo.val : ℤ)) (7 * 192000 - 5 * (a.hi.val : ℤ))

/-- The four factors separate into a constant, a cubic in speed, and a
linear polynomial in the transverse parameter. -/
private def weight : Fin 4 → ℤ :=
  ![120000000000, 120000000000, 120000000000, 229268907503]

private def cubic (a : Span) : Fin 4 → Poly 3 :=
  let d := mul (coord a) (gap a)
  ![mul d grid, mul d (coord a), mul d grid, mul (mul grid grid) grid]

private def transverse (a : Span) : Fin 4 → Poly 1 := ![grid, grid, coord a, grid]

private def product (c : Cell) (k l : Fin 4) (i : Fin 7) (j : Fin 3) : ℤ :=
  (weight k * weight l) * mul (cubic c.rho k) (cubic c.rho l) i *
    mul (transverse c.t k) (transverse c.t l) j

/-- One integer matrix for each of the 21 bidegree indices. -/
def coeff (c : Cell) (A : Form) (i : Fin 7) (j : Fin 3) (r s : Fin 8) : ℤ :=
  ∑ k, ∑ l, product c k l i j * A k l r s

noncomputable section

private def width (a : Span) : ℝ := 192000 * ((a.hi.val : ℝ) - a.lo.val)

def scale (c : Cell) : ℝ := 10^9 * width c.rho ^ 3 * width c.t

private def atSpan {n : ℕ} (a : Span) (x : ℝ) (p : Poly n) : ℝ :=
  value (a.hi.val - 192000*x) (192000*x - a.lo.val) p

private theorem atSpan_mul {m n : ℕ} (a : Span) (x : ℝ) (p : Poly m) (q : Poly n) :
    atSpan a x (mul p q) = atSpan a x p * atSpan a x q := value_mul _ _ _ _

private theorem atSpan_grid (a : Span) (x : ℝ) :
    atSpan a x grid = width a := by
  rw [atSpan, grid, value_linear, width]
  push_cast
  ring

private theorem atSpan_coord (a : Span) (x : ℝ) :
    atSpan a x (coord a) = width a * x := by
  rw [atSpan, coord, value_linear, width]
  push_cast
  ring

private theorem atSpan_gap (a : Span) (x : ℝ) :
    atSpan a x (gap a) = width a * (7-5*x) := by
  rw [atSpan, gap, value_linear, width]
  push_cast
  ring

variable {ρ t : ℝ} {cell : Cell}

private theorem pivot_clear (hd : 0 < 120*ρ*(7-5*ρ)) :
    10^9 * (120*ρ*(7-5*ρ)) * pivot ceiling ρ = 229268907503 := by
  have clear (u : ℝ) (hu : 0 < u) :
      10^9 * u * (4 * (ceiling / (4*u/15)) / 15) = 229268907503 := by
    unfold ceiling
    field_simp
  unfold pivot
  rw [show RankOneKypCostSaturation.coefficient ρ = 4 * (120*ρ*(7-5*ρ)) / 15 by
    unfold RankOneKypCostSaturation.coefficient
    ring]
  exact clear _ hd

private theorem factor_value (c : Cell) (t : ℝ) (hd : 0 < 120*ρ*(7-5*ρ)) (k : Fin 4) :
    weight k * atSpan c.rho ρ (cubic c.rho k) * atSpan c.t t (transverse c.t k) =
      (scale c * (120*ρ*(7-5*ρ))) * scalar ρ t k := by
  fin_cases k <;>
    simp [weight, cubic, transverse, scalar, atSpan_mul, atSpan_grid, atSpan_coord,
      atSpan_gap, scale]
  all_goals try ring1
  rw [← pivot_clear hd]
  ring

private theorem product_value (c : Cell) (t : ℝ) (hd : 0 < 120*ρ*(7-5*ρ)) (k l : Fin 4) :
    ∑ i : Fin 7, ∑ j : Fin 3, basis c.rho ρ 6 i.val * basis c.t t 2 j.val *
      (product c k l i j : ℝ) =
    (scale c * (120*ρ*(7-5*ρ)))^2 * (scalar ρ t k * scalar ρ t l) := by
  let r := mul (cubic c.rho k) (cubic c.rho l)
  let u := mul (transverse c.t k) (transverse c.t l)
  calc
    _ = (weight k * (weight l : ℝ)) * atSpan c.rho ρ r * atSpan c.t t u := by
      unfold atSpan value
      conv_rhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [product, r, u, Int.cast_mul, basis, monomial]
      ring
    _ = _ := by
      dsimp only [r, u]
      rw [atSpan_mul, atSpan_mul]
      have hk := factor_value c t hd k
      have hl := factor_value c t hd l
      rw [show ∀ a b d : ℝ, a^2 * (b*d) = a*b * (a*d) from by intros; ring, ← hk, ← hl]
      ring

private theorem swap {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [Finset.sum_comm (f := fun k i => ∑ j, f i j k)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem swap_pairs {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  rw [swap]
  exact Finset.sum_congr rfl fun k _ => swap (fun i j l => f i j k l)

private theorem coeff_quad (c : Cell) (A : Form) (x : Fin 8 → ℝ) (i : Fin 7) (j : Fin 3) :
    quad (coeff c A i j) x = ∑ k, ∑ l, (product c k l i j : ℝ) * quad (A k l) x := by
  simp only [quad, coeff, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The high speed endpoint of one interval is the low endpoint of the next.
The homogeneous coefficients carry no interval width at either extreme. -/
theorem speed_join (ρ σ t : Span) (A : Form) (j : Fin 3) (h : ρ.hi = σ.lo) :
    coeff ⟨ρ,t⟩ A 6 j = coeff ⟨σ,t⟩ A 0 j := by
  have same (k : Fin 4) : value 0 1 (cubic ρ k) = value 1 0 (cubic σ k) := by
    fin_cases k <;> simp [cubic, value_mul, grid, coord, gap, value_linear, h]
  have ends (k l : Fin 4) :
      mul (cubic ρ k) (cubic ρ l) 6 = mul (cubic σ k) (cubic σ l) 0 := by
    have eq : value 0 1 (mul (cubic ρ k) (cubic ρ l)) =
        value 1 0 (mul (cubic σ k) (cubic σ l)) := by rw [value_mul, value_mul, same, same]
    simpa [value, monomial, Fin.sum_univ_succ] using eq
  funext r s
  simp only [coeff, product, ends]

/-- Test the speed derivative identity on just the sixteen pairs of cubic
factors. Opposite interval widths give the weights p and q. -/
def speedIdentity (ρ σ : Span) (p q : ℤ) : Bool :=
  decide (∀ k l, p * mul (cubic ρ k) (cubic ρ l) 5 +
    q * mul (cubic σ k) (cubic σ l) 1 = 6 * (p+q) * mul (cubic σ k) (cubic σ l) 0)

theorem speed_mix {ρ σ : Span} {p q : ℤ} (h : speedIdentity ρ σ p q = true)
    (t : Span) (A : Form) (j : Fin 3) (r s : Fin 8) :
    p * coeff ⟨ρ,t⟩ A 5 j r s + q * coeff ⟨σ,t⟩ A 1 j r s =
      6 * (p+q) * coeff ⟨σ,t⟩ A 0 j r s := by
  simp only [coeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [product]
  linear_combination (weight k * weight l * mul (transverse t k) (transverse t l) j *
    A k l r s) * (of_decide_eq_true h k l)

/-- Equal homogeneous transverse coordinates give the same row at fixed speed index. -/
theorem transverse_congr (ρ c d : Span) (A : Form) (i : Fin 7) (x : Fin 8 → ℝ)
    {u v p q : ℝ} (hs : u + v = p + q)
    (ht : u*c.lo.val + v*c.hi.val = p*d.lo.val + q*d.hi.val) :
    ∑ j : Fin 3, v^j.val * u^(2-j.val) * quad (coeff ⟨ρ,c⟩ A i j) x =
      ∑ j : Fin 3, q^j.val * p^(2-j.val) * quad (coeff ⟨ρ,d⟩ A i j) x := by
  have same (k : Fin 4) :
      value u v (transverse c k) = value p q (transverse d k) := by
    fin_cases k <;> simp [transverse, grid, coord, value_linear] <;> linarith only [hs, ht]
  have expand (s : Span) (a b : ℝ) :
      ∑ j : Fin 3, b^j.val * a^(2-j.val) * quad (coeff ⟨ρ,s⟩ A i j) x =
        ∑ k, ∑ l, ((weight k * weight l * mul (cubic ρ k) (cubic ρ l) i : ℤ) : ℝ) *
          (value a b (transverse s k) * value a b (transverse s l)) * quad (A k l) x := by
    simp only [coeff_quad, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← value_mul]
    simp only [value, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [product, Int.cast_mul, monomial]
    ring
  simp only [expand, same]

/-- Exact coefficient identity with all homogeneous and grid factors retained. -/
theorem expansion (c : Cell) (A : Form) (t : ℝ) (hd : 0 < 120*ρ*(7-5*ρ)) (x : Fin 8 → ℝ) :
    ∑ i : Fin 7, ∑ j : Fin 3, basis c.rho ρ 6 i.val * basis c.t t 2 j.val *
      quad (coeff c A i j) x = (scale c * (120*ρ*(7-5*ρ)))^2 * eval A ρ t x := by
  simp only [coeff_quad, eval, Finset.mul_sum]
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [← mul_assoc, ← product_value c t hd k l]
  simp only [Finset.sum_mul, mul_assoc]

theorem scale_pos (hbox : cell.rho.lo.val < cell.rho.hi.val ∧ cell.t.lo.val < cell.t.hi.val) :
    0 < scale cell := by
  have hw (a : Span) (ha : a.lo.val < a.hi.val) : 0 < width a :=
    mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast ha))
  exact mul_pos (mul_pos (by norm_num) (pow_pos (hw _ hbox.1) _)) (hw _ hbox.2)

variable {A : Form} {x : Fin 8 → ℝ}

/-- Homogeneous weights remain nonnegative on the entire closed cell,
including corners where some or all but one of the weights vanish. -/
theorem eval_nonneg
    (hbox : cell.rho.lo.val < cell.rho.hi.val ∧ cell.t.lo.val < cell.t.hi.val)
    (h : Inside cell ρ t) (hd : 0 < 120*ρ*(7-5*ρ))
    (hcoeff : ∀ i j, 0 ≤ quad (coeff cell A i j) x) :
    0 ≤ eval A ρ t x := by
  have hb {a : Span} {z : ℝ} (ha : Contains a z) (n i : ℕ) : 0 ≤ basis a z n i :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr ha.1) _) (pow_nonneg (sub_nonneg.mpr ha.2) _)
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (mul_pos (scale_pos hbox) hd))
  rw [← expansion cell A t hd x]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hb h.1 _ _) (hb h.2 _ _)) (hcoeff i j)

/-- The only matrix premises here are the 21 executable integer tests. -/
theorem checked_nonneg
    (hbox : cell.rho.lo.val < cell.rho.hi.val ∧ cell.t.lo.val < cell.t.hi.val)
    (h : Inside cell ρ t) (hd : 0 < 120*ρ*(7-5*ρ))
    (hcoeff : ∀ i j, check (coeff cell A i j) = true) (x : Fin 8 → ℝ) :
    0 ≤ eval A ρ t x :=
  eval_nonneg hbox h hd (fun i j => quad_nonneg (hcoeff i j) x)

end
end Mhd.RankOneKypMomentCover.Bernstein
