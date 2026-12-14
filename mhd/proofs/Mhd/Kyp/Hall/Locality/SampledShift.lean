import Mhd.Kyp.Hall.Locality.SampledWindows
import Mathlib.Algebra.BigOperators.Field

/-!
# Positive shifts with uniformly small sine response

Average uniform distributions on consecutive dyadic blocks. The sine
response of a block is small both near zero and at high frequencies.
A rational potential combines the two estimates and telescopes exactly
under doubling, without choosing a frequency cutoff.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset

private theorem sine_growth (t : ℝ) (i : ℕ) :
    |sin (i*t)| ≤ 2*i*|sin (t/2)| := by
  have step (x y : ℝ) : |sin (x+y)| ≤ |sin x| + |sin y| := by
    rw [sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [add_mul,one_mul]
    have h := step (t/2) (t/2)
    rw [add_halves] at h
    exact (step (i*t) t).trans (by linarith only [ih,h])

private theorem sine_decay (t : ℝ) (n : ℕ) :
    |sin (t/2)| * |∑ i ∈ Ico n (2*n), sin (i*t)| ≤ 1 := by
  let u (i : ℕ) := -cos (i*t-t/2)
  have step (i : ℕ) : 2*sin (t/2)*sin (i*t) = u (i+1) - u i := by
    unfold u
    push_cast
    rw [show ((i:ℝ)+1)*t-t/2 = i*t+t/2 by ring,cos_add,cos_sub]
    ring
  have h : 2*sin (t/2)*(∑ i ∈ Ico n (2*n), sin (i*t)) = u (2*n) - u n := by
    rw [Finset.mul_sum]
    simp_rw [step]
    exact sum_Ico_sub u (by omega)
  have b (i : ℕ) : |u i| ≤ 1 := by simpa [u] using abs_cos_le_one (i*t-t/2)
  have hb := (congrArg abs h).trans_le ((abs_sub _ _).trans (add_le_add (b (2*n)) (b n)))
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc] at hb
  linarith only [hb]

-- After clearing denominators the three summands cost at most 4u, 3u and 2u.
private theorem potential {u a : ℝ} (hu : 0 ≤ u)
    (hg : a ≤ 4*u) (hb : a ≤ 1) (hd : u*a ≤ 1) :
    a ≤ 9/(1+u) - 9/(1+2*u) := by
  rw [div_sub_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  linarith only [hg,mul_le_mul_of_nonneg_left hb hu,mul_le_mul_of_nonneg_left hd hu]

private theorem block_bound {n : ℕ} (hn : 0 < n) (t : ℝ) :
    |(∑ i ∈ Ico n (2*n), sin (i*t))/(n:ℝ)| ≤
      9/(1+n*|sin (t/2)|) - 9/(1+2*(n*|sin (t/2)|)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_div,abs_of_pos hp]
  have mean (c : ℝ) (hc : ∀ i ∈ Ico n (2*n), |sin (i*t)| ≤ c) :
      |∑ i ∈ Ico n (2*n), sin (i*t)|/(n:ℝ) ≤ c := by
    rw [div_le_iff₀ hp]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hc)).trans ?_
    rw [sum_const,Nat.card_Ico,show 2*n-n = n by omega,nsmul_eq_mul,mul_comm]
  apply potential (by positivity)
  · apply mean
    intro i hi
    have hi' : (i:ℝ) ≤ 2*n := by exact_mod_cast (mem_Ico.mp hi).2.le
    exact (sine_growth t i).trans (by
      linarith only [mul_le_mul_of_nonneg_right hi' (abs_nonneg (sin (t/2)))])
  · exact mean 1 fun _ _ => abs_sin_le_one _
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left (sine_decay t n) hp.le]

/-- An average of integer shifts with small imaginary part on the whole circle. -/
theorem shifts {r h : ℕ} (hr : 0 < r) (hh : 0 < h) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ Icc h (2^r*h), w i) = 1 ∧
      ∀ t : ℝ, |∑ i ∈ Icc h (2^r*h), w i * sin (i*t)| ≤ 9/(r:ℝ) := by
  let L (j : ℕ) := 2^j*h
  have pos (j : ℕ) : 0 < L j := by unfold L; positivity
  have dbl (j : ℕ) : L (j+1) = 2*L j := by simp [L,pow_succ',mul_assoc]
  let W (j i : ℕ) : ℝ := if i ∈ Ico (L j) (2*L j) then 1/(L j:ℝ) else 0
  let w (i : ℕ) := (∑ j ∈ range r, W j i)/(r:ℝ)
  have ev (f : ℕ → ℝ) : (∑ i ∈ Icc h (2^r*h), w i*f i) =
      (∑ j ∈ range r, (∑ i ∈ Ico (L j) (2*L j), f i)/(L j:ℝ))/(r:ℝ) := by
    simp only [w,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    have sub : Ico (L j) (2*L j) ⊆ Icc h (2^r*h) := by
      intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      rw [← dbl] at up
      exact mem_Icc.mpr ⟨(Nat.le_mul_of_pos_left h (by positivity : 0 < 2^j)).trans lo,
        up.le.trans (Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide)
          (mem_range.mp hj)))⟩
    rw [← sum_subset sub (f := fun i => W j i * f i)
      (fun i _ hi => by simp only [W,if_neg hi,zero_mul])]
    simp only [W,ite_mul,one_div,zero_mul]
    rw [← inv_mul_eq_div,Finset.mul_sum]
    exact sum_congr rfl fun i hi => if_pos hi
  refine ⟨w,fun i => div_nonneg (sum_nonneg fun j _ => ?_) (by positivity),?_,?_⟩
  · unfold W
    split <;> positivity
  · have e := ev (fun _ => 1)
    have card (j : ℕ) : 2*L j-L j = L j := by omega
    simp [card,(pos _).ne',hr.ne'] at e
    exact e
  intro t
  rw [ev (fun i => sin (i*t)),abs_div,abs_of_pos (by positivity : (0:ℝ) < r)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let P (j : ℕ) := 9/(1+L j*|sin (t/2)|)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => P j-P (j+1)) ?_).trans ?_)
  · intro j _
    simpa only [P,dbl,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using block_bound (pos j) t
  rw [sum_range_sub']
  have h0 : P 0 ≤ 9 := by
    unfold P
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ (L 0:ℝ)*|sin (t/2)| by positivity]
  have hr' : 0 ≤ P r := by unfold P; positivity
  linarith only [h0,hr']

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
