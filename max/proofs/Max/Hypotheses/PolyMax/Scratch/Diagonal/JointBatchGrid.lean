import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVote

/-! # Two adjustments with a finite choice of coefficients

Write v for the signed response at the original start and c
for the oriented cost at the probe. Keep a fraction of v(a).
A second adjustment controls the residual c minus its part
proportional to v. Only the cost of a itself needs a bound.
The coefficient of the second adjustment is exactly n.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGrid

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {ι : Type*} {V : Finset ι} {a : ι} {b n : ℕ}

def grid (b n : ℕ) := Icc (-(16*4^b*(n:ℤ)+2)) (16*4^b*(n:ℤ)+2)

def scale (b : ℕ) (z : ℤ) : ℝ := z/(8*2^b)

theorem count (b : ℕ) (hn : 0 < n) : (grid b n).card ≤ 37*4^b*n := by
  rw [grid,Int.card_Icc,Int.toNat_le]
  push_cast
  have le : 1 ≤ (4:ℤ)^b*(n:ℤ) := by
    exact_mod_cast (show 1 ≤ 4^b*n from Nat.one_le_iff_ne_zero.mpr (by positivity))
  linarith only [le]

theorem multiple {z : ℤ} (hz : z ∈ grid b n) (hn : 0 < n) :
    |scale b z| ≤ 3*(2:ℝ)^b*n := by
  have le : |(z:ℝ)| ≤ 16*(4:ℝ)^b*n+2 := by
    rw [abs_le]
    exact_mod_cast mem_Icc.mp hz
  have big : 1 ≤ (4:ℝ)^b*n := by
    exact_mod_cast (show 1 ≤ 4^b*n from Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [scale,abs_div,abs_of_pos (by positivity : (0:ℝ) < 8*2^b),
    div_le_iff₀ (by positivity),show 3*(2:ℝ)^b*n*(8*2^b)=24*4^b*n by
      rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm]
      ring]
  linarith only [le,big]

theorem round {s : ℝ} (h : |s| ≤ 2*(2:ℝ)^b*n) :
    ∃ z ∈ grid b n, 1 ≤ (s-scale b z)*(8*2^b) ∧ (s-scale b z)*(8*2^b) ≤ 2 := by
  let t := s*(8*2^b)
  let z := ⌊t⌋ - 1
  have ht : |t| ≤ 16*(4:ℝ)^b*n := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<8*2^b)]
    refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 8*2^b)).trans_eq ?_
    rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm]
    ring
  have lo := Int.floor_le t
  have hi := Int.lt_floor_add_one t
  have hz : (z:ℝ) = (⌊t⌋:ℝ)-1 := by simp [z]
  have ok : -(16*(4:ℝ)^b*n+2) ≤ (z:ℝ) ∧ (z:ℝ) ≤ 16*4^b*n+2 := by
    constructor <;> linarith only [lo,hi,hz,abs_le.mp ht]
  refine ⟨z,mem_Icc.mpr (by exact_mod_cast ok),?_⟩
  rw [sub_mul,scale,div_mul_cancel₀ _ (by positivity : (8:ℝ)*2^b ≠ 0)]
  change 1 ≤ t - z ∧ t - z ≤ 2
  constructor <;> linarith only [lo,hi,hz]

def adjust (V : Finset ι) (n b : ℕ) (r a : ι) (z : ℤ) (v : ι → ℝ) :=
  (∑ l ∈ V, v l) - n*v r - scale b z*v a

private theorem ratios {v : ι → ℝ} (size : V.card ≤ n) (nz : v a ≠ 0)
    (le : ∀ l ∈ V, |v l| ≤ (2:ℝ)^b*|v a|) (r : ι) (hr : r ∈ V) :
    |(∑ l ∈ V, v l/v a) - n*(v r/v a)| ≤ 2*(2:ℝ)^b*n := by
  have one (l) (hl : l ∈ V) : |v l / v a| ≤ (2:ℝ)^b := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr nz)]
    exact le l hl
  have many := (abs_sum_le_sum_abs ..).trans (sum_le_sum one)
  rw [sum_const,nsmul_eq_mul] at many
  have card : (V.card:ℝ) ≤ n := by exact_mod_cast size
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  linarith only [many,mul_le_mul_of_nonneg_right card (by positivity : (0:ℝ) ≤ 2^b),
    mul_le_mul_of_nonneg_left (one r hr) (Nat.cast_nonneg (α := ℝ) n)]

theorem either {s φ : ℝ} (unit : |φ| = 1) (h : |s| ≤ 2*(2:ℝ)^b*n) :
    ∃ z ∈ grid b n, ∃ t : ℝ, 1 ≤ t*(8*2^b) ∧ t*(8*2^b) ≤ 2 ∧
      s - scale b z = t * φ := by
  rcases le_or_gt 0 φ with pos | neg
  · rw [abs_of_nonneg pos] at unit
    obtain ⟨z,hz,lo,hi⟩ := round h
    exact ⟨z,hz,_,lo,hi,by rw [unit,mul_one]⟩
  rw [abs_of_neg neg] at unit
  obtain ⟨z,hz,lo,hi⟩ := round (show |-s| ≤ 2*(2:ℝ)^b*n by rwa [abs_neg])
  have ok : -z ∈ grid b n := by
    rw [grid,mem_Icc] at hz ⊢
    omega
  refine ⟨-z,ok,_,lo,hi,?_⟩
  rw [show φ = -1 by linarith only [unit],scale,scale,Int.cast_neg]
  ring

theorem select (v c : ι → ℝ) {φ : ℝ} (unit : |φ| = 1) (size : V.card ≤ n)
    (ha : a ∈ V) (nz : v a ≠ 0)
    (le : ∀ l ∈ V, |v l| ≤ (2:ℝ)^b*|v a|) :
    ∃ r ∈ V, ∃ z ∈ grid b n, ∃ t : ℝ, 1 ≤ t*(8*2^b) ∧ t*(8*2^b) ≤ 2 ∧
      adjust V n b r a z v = t*(φ*v a) ∧ adjust V n b r a z c ≤ t*(φ*c a) := by
  let residual := fun l => c l - v l/v a*c a
  obtain ⟨r,hr,maximal⟩ := V.exists_max_image residual ⟨a,ha⟩
  have nn : 0 ≤ residual r := by simpa [residual,nz] using maximal a ha
  have hi := sum_le_sum maximal
  rw [sum_const,nsmul_eq_mul] at hi
  have bound := hi.trans (mul_le_mul_of_nonneg_right
    (show (V.card:ℝ) ≤ n by exact_mod_cast size) nn)
  obtain ⟨z,hz,t,lo,up,eq⟩ := either unit (ratios size nz le r hr)
  refine ⟨r,hr,z,hz,t,lo,up,?_,?_⟩
  · rw [adjust,← mul_assoc,← eq,← sum_div]
    field_simp
  rw [← mul_assoc,← eq]
  dsimp only [residual] at bound
  rw [sum_sub_distrib,← sum_mul] at bound
  unfold adjust
  linarith only [bound]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGrid
