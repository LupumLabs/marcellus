import Mhd.Certificates.Polynomial.ComplementOptimum
import Mhd.Kyp.Hall.Locality.SampledDilation

/-!
# The top cosine gives the full rule

Use minus the cosine of frequency floor(m/2), counting reflected
samples twice. This works for both parities. Every signed moment
rule is a unique normalized cosine polynomial times these weights.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset Polynomial Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m n d r : ℕ} {f g : ℝ → ℝ}

private theorem top_sum (hd : d < m/2) (hf : Harmonics d f) :
    ∑ j ∈ range m, cos (↑(m/2:ℕ)*point m j) * f (point m j) = 0 := by
  have hz (k : ℕ) (hk : 0 < k) (hu : k < m) :
      ∑ j ∈ range m, cos (k*point m j) = 0 := by
    have h := fold_wave (show 0 < m by omega) k 0
    rw [if_neg (Nat.not_dvd_of_pos_of_lt hk hu)] at h
    simpa only [fold,zero_add,point] using h
  induction hf with
  | add _ _ u v => simp only [mul_add,sum_add_distrib,u,v,add_zero]
  | scale a _ u => simp only [mul_left_comm _ a,← Finset.mul_sum,u,mul_zero]
  | wave k hk =>
    have e (t : ℝ) : cos (↑(m/2:ℕ)*t)*cos (k*t) =
        (cos (↑(m/2+k:ℕ)*t) + cos (↑(m/2-k:ℕ)*t))/2 := by
      rw [Nat.cast_add,Nat.cast_sub (by omega),add_mul,sub_mul,cos_add,cos_sub]
      ring
    simp only [e,div_eq_mul_inv,← Finset.sum_mul,sum_add_distrib,
      hz (m/2+k) (by omega) (by omega),hz (m/2-k) (by omega) (by omega),add_zero,zero_mul]

private def copies (m j : ℕ) : ℝ := 1 + if 2*j < m then 1 else 0

private theorem half_sum (b : ℕ → ℝ) :
    (∑ i : Fin (m/2), copies m (i.val+1) * b (i.val+1)) =
      (∑ j ∈ Ico 1 (m/2+1), b j) + ∑ j ∈ Ico 1 ((m+1)/2), b j := by
  have h : (∑ i : Fin (m/2), copies m (i.val+1) * b (i.val+1)) =
      ∑ j ∈ Ico 1 (m/2+1), copies m j * b j := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel,← Fin.sum_univ_eq_sum_range]
    simp only [add_comm 1]
  have he : (Ico 1 (m/2+1)).filter (fun j => 2*j < m) = Ico 1 ((m+1)/2) := by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  rw [h,← he,sum_filter,← sum_add_distrib]
  simp only [copies,add_mul,one_mul,ite_mul,zero_mul]

private theorem reflect_sum (hm : 0 < m) (b : ℕ → ℝ)
    (hb : ∀ j, j < m → b (m-j) = b j) :
    (∑ i : Fin (m/2), copies m (i.val+1) * b (i.val+1)) = ∑ j ∈ Ico 1 m, b j := by
  rw [half_sum,← sum_Ico_consecutive _ (by omega : 1 ≤ m/2+1) (by omega : m/2+1 ≤ m)]
  congr 1
  refine sum_bij' (fun j _ => m-j) (fun j _ => m-j) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Ico]; omega
  · simp only [mem_Ico]; omega
  · simp only [mem_Ico]; omega
  · simp only [mem_Ico]; omega
  exact fun j hj => (hb j (by have := mem_Ico.mp hj; omega)).symm

theorem angle_point (i : Fin (m/2)) : angle m i = point m (i.val+1) := by
  unfold angle point
  push_cast
  ring

/-- Signed weights for the highest degree below the live sample count. -/
def topWeight (m : ℕ) (i : Fin (m/2)) : ℝ :=
  copies m (i.val+1) * -cos (↑(m/2:ℕ)*angle m i)

theorem topWeight_moments (hd : d+1 = m/2) : Moments d (node m) (topWeight m) := by
  intro k
  have hm : 0 < m := by omega
  let f (t : ℝ) := cos t ^ k.val
  have hf : Harmonics d f := by
    simpa only [eval_pow,eval_X] using Harmonics.of_polynomial
      (show (X ^ k.val : ℝ[X]).natDegree ≤ d by rw [natDegree_X_pow]; omega)
  let b (j : ℕ) := cos (↑(m/2:ℕ)*point m j) * f (point m j)
  have hb (j : ℕ) (hj : j < m) : b (m-j) = b j := by
    have e : point m (m-j) = 2*π-point m j := by
      unfold point
      rw [Nat.cast_sub hj.le]
      field_simp
    simp only [b,f,e,mul_sub,cos_nat_mul_two_pi_sub,cos_two_pi_sub]
  have h : ∑ j ∈ range m, b j = 0 := top_sum (by omega) hf
  rw [← sum_range_add_sum_Ico _ hm,sum_range_one,show b 0 = 1 by simp [b,f,point],
    ← reflect_sum hm b hb] at h
  rw [eq_neg_of_add_eq_zero_left h,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [topWeight,node,angle_point,b,f,mul_neg,neg_mul,mul_assoc]

/-- All moment rules, with the multiplier determined on the whole line. -/
theorem moments_iff_topWeight (hn : d+r+1 = m/2) {w : Fin (m/2) → ℝ} :
    Moments d (node m) w ↔ ∃! g, Harmonics r g ∧ g 0 = 1 ∧
      ∀ i, w i = topWeight m i * g (angle m i) := by
  have h := moments_iff_complement (w := w) (node_injective m)
    (fun i => (node_lt_one i).ne) (by simpa using hn : d+r+1 = Fintype.card (Fin (m/2)))
    (topWeight_moments hn)
  constructor
  · intro hw
    obtain ⟨q,⟨hq,hq1,he⟩,hu⟩ := h.mp hw
    refine ⟨fun t => q.eval (cos t),⟨Harmonics.of_polynomial hq,by simpa using hq1,he⟩,?_⟩
    rintro g ⟨hg,hg0,hwg⟩
    obtain ⟨p,hp,he'⟩ := hg.as_polynomial
    have e : p = q := hu p ⟨hp,by simpa using (he' 0).trans hg0,fun i => by
      rw [node,he',hwg]⟩
    subst p
    exact (funext he').symm
  rintro ⟨g,⟨hg,hg0,he⟩,_⟩
  obtain ⟨p,hp,he'⟩ := hg.as_polynomial
  have hp1 : p.eval 1 = 1 := by simpa using (he' 0).trans hg0
  have hw : w = fun i => topWeight m i * p.eval (node m i) := by
    funext i
    rw [node,he',he]
  rw [hw]
  exact complement_moments (topWeight_moments hn) hp hp1

/-- On even grids only the last live point has multiplicity one. -/
theorem topWeight_even (i : Fin (2*n/2)) :
    topWeight (2*n) i = (if i.val+1 = n then 1 else 2) * (-1:ℝ)^i.val := by
  have hn : 0 < n := by have := i.isLt; omega
  have e : (↑(2*n/2:ℕ):ℝ)*angle (2*n) i = ↑(i.val+1:ℕ)*π := by
    conv_lhs => lhs; rw [Nat.mul_div_cancel_left n (by decide : 0 < 2)]
    rw [angle]
    push_cast
    field_simp
  rw [topWeight,e,cos_nat_mul_pi,pow_succ,mul_neg_one,neg_neg]
  congr 1
  unfold copies
  split <;> split <;> first | omega | norm_num

/-- On odd grids a half-angle factor replaces the Nyquist exception. -/
theorem topWeight_odd (i : Fin ((2*n+1)/2)) :
    topWeight (2*n+1) i = 2 * (-1:ℝ)^i.val * cos (angle (2*n+1) i/2) := by
  have e : (↑((2*n+1)/2:ℕ):ℝ)*angle (2*n+1) i =
      ↑(i.val+1:ℕ)*π - angle (2*n+1) i/2 := by
    conv_lhs => lhs; rw [show (2*n+1)/2 = n by omega]
    rw [angle]
    push_cast
    field_simp
    ring
  rw [topWeight,e,cos_nat_mul_pi_sub,pow_succ,mul_neg_one,copies,if_pos (by omega)]
  ring

def complementMass (m : ℕ) (g : ℝ → ℝ) : ℝ :=
  mass (fun i => topWeight m i * g (angle m i))

theorem complementMass_even (hn : 0 < n) (g : ℝ → ℝ) :
    complementMass (2*n) g =
      2*(∑ j ∈ Ico 1 n, |g (point (2*n) j)|) + |g (point (2*n) n)| := by
  let b (j : ℕ) := |g (point (2*n) j)|
  have h := half_sum (m := 2*n) b
  rw [show (2*n/2+1) = n+1 by omega,show (2*n+1)/2 = n by omega,sum_Ico_succ_top hn] at h
  calc
    _ = ∑ i : Fin (2*n/2), copies (2*n) (i.val+1) * b (i.val+1) := by
      unfold complementMass mass
      refine sum_congr rfl fun i _ => ?_
      dsimp only
      rw [topWeight_even,angle_point,abs_mul,abs_mul,abs_neg_one_pow,mul_one]
      congr 1
      unfold copies
      split <;> split <;> first | omega | norm_num
    _ = _ := by rw [h]; unfold b; ring

theorem complementMass_odd (g : ℝ → ℝ) :
    complementMass (2*n+1) g = 2 * ∑ j ∈ Ico 1 (n+1),
      cos (point (2*n+1) j/2) * |g (point (2*n+1) j)| := by
  let b (j : ℕ) := cos (point (2*n+1) j/2) * |g (point (2*n+1) j)|
  have h := half_sum (m := 2*n+1) b
  rw [show ((2*n+1)/2+1) = n+1 by omega,show (2*n+1+1)/2 = n+1 by omega,← two_mul] at h
  refine Eq.trans ?_ h
  unfold complementMass mass
  refine sum_congr rfl fun i _ => ?_
  have hc : 0 ≤ cos (angle (2*n+1) i/2) := by
    obtain ⟨h1,h2⟩ := angle_mem i
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  dsimp only
  rw [topWeight_odd,abs_mul,abs_mul,abs_mul,abs_neg_one_pow,abs_of_nonneg hc,
    abs_of_pos (by norm_num : (0:ℝ) < 2),angle_point,copies,if_pos (by omega)]
  unfold b
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
