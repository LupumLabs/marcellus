import Mhd.Kyp.Hall.Locality.SampledHarmonics

/-!
# A cosine polynomial with prescribed contacts on a subgrid

The kernel has value 2n at zero and equals sin(nt) cot(t/2) elsewhere
on the half circle. Adding a multiple of it to cos(nt) preserves its
values at the nonzero extrema of that wave. On a grid with q steps per half period,
choose the multiple so that the first sample is also a contact.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled.Resonance
noncomputable section

open Real Finset

variable {q n : ℕ}

def kernel (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range n, (cos (k*t) + cos (↑(k+1:ℕ)*t))

theorem kernel_degree (n : ℕ) : Harmonics n (kernel n) := by
  refine Harmonics.sum (range n) (fun k t => cos (k*t) + cos (↑(k+1:ℕ)*t)) ?_
  intro k hk
  exact (Harmonics.wave k (mem_range.mp hk).le).add (Harmonics.wave (k+1) (mem_range.mp hk))

theorem kernel_zero (n : ℕ) : kernel n 0 = 2*n := by
  simp [kernel]
  ring

theorem kernel_identity (n : ℕ) (t : ℝ) :
    kernel n t * sin (t/2) = sin (n*t) * cos (t/2) := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have h : kernel (n+1) t = kernel n t + (cos (n*t) + cos (↑(n+1:ℕ)*t)) :=
      sum_range_succ _ n
    rw [h,add_mul,ih]
    have e : (↑(n+1:ℕ):ℝ)*t = n*t+t/2+t/2 := by push_cast; ring
    rw [e]
    have h₁ := sin_sub (n*t+t/2+t/2) (t/2)
    rw [add_sub_cancel_right,sin_add (n*t)] at h₁
    linarith only [h₁]

/-- At integer multiples of π/q the two shifted cosines have absolute
value at most cos(π/(2q)). -/
private theorem phase_bound {r : ℕ} {a : ℝ} (ha : 0 < a) (hq : q*a = π)
    (hr : r < q) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ tan (a/2)) :
    |cos (r*a) + b*sin (r*a)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with h|h
  · simp [h]
  have hl : a ≤ r*a := le_mul_of_one_le_left ha.le (by exact_mod_cast h)
  have hm : r*a + a ≤ π := by
    rw [← hq]
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (show r+1 ≤ q from hr)) ha.le
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ r*a by positivity) (by linarith)
  have hc : 0 < cos (a/2) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  refine abs_le.mpr ⟨by linarith only [neg_one_le_cos (r*a),mul_nonneg hb hs],?_⟩
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hu hs) _)
  rw [tan_eq_sin_div_cos]
  have he := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ a/2 by positivity)
    (show r*a-a/2 ≤ π by linarith) (by linarith)
  rw [cos_sub] at he
  field_simp
  linarith only [he]

private theorem grid_bound {a : ℝ} (ha : 0 < a) (hq : q*a = π)
    (j : ℕ) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ tan (a/2)) :
    |cos (j*a) + b*sin (j*a)| ≤ 1 := by
  have hq' : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; exact pi_ne_zero hq.symm)
  have e : j*a = ↑(j%q:ℕ)*a + ↑(j/q:ℕ)*π := by
    rw [← hq,← mul_assoc,← add_mul]
    congr 1
    exact_mod_cast (by rw [mul_comm,Nat.mod_add_div] : j = j%q + j/q*q)
  rw [e,cos_add,sin_add,sin_nat_mul_pi,cos_nat_mul_pi]
  have h := phase_bound ha hq (Nat.mod_lt j hq') b hb hu
  convert h using 1
  conv_rhs => rw [← one_mul |cos _ + _|,← abs_neg_one_pow (α := ℝ) (j/q),← abs_mul]
  congr 1
  ring

def trial (n : ℕ) (a : ℝ) (t : ℝ) :=
  cos (n*t) + (tan (a/2) * tan (a/n/2)) * kernel n t

theorem trial_degree (n : ℕ) (a : ℝ) : Harmonics n (trial n a) :=
  (Harmonics.wave n le_rfl).add ((kernel_degree n).scale _)

theorem trial_zero (n : ℕ) (a : ℝ) :
    trial n a 0 = 1 + 2*n*tan (a/2)*tan (a/n/2) := by
  rw [trial,mul_zero,cos_zero,kernel_zero]
  ring

private theorem trial_eq (n : ℕ) (a t : ℝ) (ht : 0 < t) (hu : t ≤ π) :
    trial n a t = cos (n*t) + (tan (a/2) * tan (a/n/2) * cos (t/2) / sin (t/2))*sin (n*t) := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by positivity) (by linarith)
  unfold trial
  rw [eq_div_iff hs.ne' |>.mpr (kernel_identity n t)]
  ring

variable {a t : ℝ}

private theorem step_le (ha : 0 < a) (hn : 0 < n) : a/n ≤ a :=
  div_le_self ha.le (by exact_mod_cast hn)

theorem trial_bound (ha : 0 < a) (hp : a < π) (hq : q*a = π) (hn : 0 < n)
    (ht : a/n ≤ t) (hu : t ≤ π) (j : ℕ) (hj : n*t = j*a) :
    |trial n a t| ≤ 1 := by
  have hd := step_le ha hn
  have h₀ : 0 < a/n := by positivity
  have h₁ : 0 < t := h₀.trans_le ht
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by positivity) (by linarith)
  have hc : 0 < cos (a/n/2) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hk := cos_nonneg_of_mem_Icc (show t/2 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith,by linarith⟩)
  have hta := tan_pos_of_pos_of_lt_pi_div_two (show 0 < a/2 by positivity) (by linarith)
  have htb := tan_pos_of_pos_of_lt_pi_div_two (show 0 < a/n/2 by positivity) (by linarith)
  rw [trial_eq n a t h₁ hu,hj]
  apply grid_bound ha hq j _ (by positivity)
  rw [div_le_iff₀ hs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hta.le
  rw [tan_eq_sin_div_cos,div_mul_eq_mul_div,div_le_iff₀ hc]
  have hx := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t/2-a/n/2 by linarith)
    (by linarith)
  rw [sin_sub] at hx
  linarith only [hx]

theorem trial_first (ha : 0 < a) (hp : a < π) (hn : 0 < n) :
    trial n a (a/n) = 1 := by
  have hd := step_le ha hn
  have h₀ : 0 < a/n := by positivity
  have hc : 0 < cos (a/n/2) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < a/n/2 by positivity) (by linarith)
  have hc' : 0 < cos (a/2) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  rw [trial_eq _ _ _ h₀ (hd.trans hp.le),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have he : tan (a/2) * tan (a/n/2) * cos (a/n/2) / sin (a/n/2) = tan (a/2) := by
    rw [tan_eq_sin_div_cos (a/n/2),mul_assoc,div_mul_cancel₀ _ hc.ne',mul_div_cancel_right₀ _ hs.ne']
  rw [he,tan_eq_sin_div_cos]
  have e := cos_sub a (a/2)
  rw [show a-a/2 = a/2 by ring] at e
  field_simp
  linarith only [e]

theorem trial_multiple (ht : 0 < t) (hu : t ≤ π) (k : ℕ) (hk : n*t = k*π) :
    trial n a t = (-1:ℝ)^k := by
  rw [trial_eq _ _ _ ht hu,hk,cos_nat_mul_pi,sin_nat_mul_pi,mul_zero,add_zero]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled.Resonance
