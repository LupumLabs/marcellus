import Mhd.Kyp.Hall.Locality.SampledFraction

/-!
# Paired cosine certificates for a sampled degree

On a grid of 2n points, alternating signs shift the frequencies below n
away from the constant mode. A dual cosine sum of degree n-d therefore
tests every degree below d. Only samples 1 through n are needed for
either certificate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset
open Mhd.Certificates.Polynomial.SignedMoments

variable {n d : ℕ} {f g : ℝ → ℝ}

/-- The alternating sample sum kills every cosine of frequency below n. -/
theorem Harmonics.alternating_sum_eq_zero (hf : Harmonics d f) (hd : d < n) :
    ∑ j ∈ range (2*n), (-1:ℝ)^j*f (point (2*n) j) = 0 := by
  induction hf with
  | add _ _ u v => simp only [mul_add,sum_add_distrib,u,v,add_zero]
  | scale a _ u => simp only [mul_left_comm _ a,← Finset.mul_sum,u,mul_zero]
  | wave k hk =>
    have hn : 0 < n := by omega
    have h := fold_wave (show 0 < 2*n by omega) (n-k) 0
    rw [if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))] at h
    simp only [fold,zero_add] at h
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    have shift : (↑(n-k):ℝ)*point (2*n) j = j*π-k*point (2*n) j := by
      rw [Nat.cast_sub (by omega),sub_mul]
      congr 1
      unfold point
      push_cast
      field_simp
    change _ = cos (↑(n-k)*point (2*n) j)
    rw [shift,cos_nat_mul_pi_sub]

private theorem reflect (hf : Harmonics d f) {j : ℕ} (hj : j < 2*n) :
    f (point (2*n) (2*n-j)) = f (point (2*n) j) := by
  obtain ⟨a,h⟩ := hf.to_coeff
  have hn : 0 < n := by omega
  have e : point (2*n) (2*n-j) = 2*π-point (2*n) j := by
    unfold point
    rw [Nat.cast_sub hj.le]
    field_simp
  rw [← h,← h,e,cos_two_pi_sub]

/-- Count the interior samples twice and the Nyquist sample once. -/
theorem Harmonics.reflected_mass (hf : Harmonics d f) (hn : 0 < n) :
    (∑ j ∈ Ico 1 (2*n), |f (point (2*n) j)|) =
      2*(∑ j ∈ Ico 1 n, |f (point (2*n) j)|) + |f (point (2*n) n)| := by
  have h : (∑ j ∈ Ico (n+1) (2*n), |f (point (2*n) j)|) =
      ∑ j ∈ Ico 1 n, |f (point (2*n) j)| := by
    refine sum_bij' (fun j _ => 2*n-j) (fun j _ => 2*n-j) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Ico]; omega
    · simp only [mem_Ico]; omega
    · simp only [mem_Ico]; omega
    · simp only [mem_Ico]; omega
    exact fun j hj => congrArg abs (reflect hf (mem_Ico.mp hj).2).symm
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ n+1) (by omega),h,
    sum_Ico_succ_top hn]
  ring

/-- Removing the zero sample recovers the value of any lower degree
candidate from the alternating dual weights. -/
theorem Harmonics.alternating_identity {e : ℕ} (hf : Harmonics e f)
    (hg : Harmonics (n-d) g) (hg0 : g 0 = 1) (he : e < d) (hd : d ≤ n) :
    f 0 = ∑ j ∈ Ico 1 (2*n), (-1:ℝ)^(j+1)*(f (point (2*n) j)*g (point (2*n) j)) := by
  have h := (hf.mul hg).alternating_sum_eq_zero (n := n) (by omega)
  rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ 2*n)] at h
  simp only [sum_range_one,pow_zero,one_mul,show point (2*n) 0 = 0 by simp [point],
    hg0,mul_one] at h
  simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h

/-- A dual of mass at most six excludes all smaller degrees because the
primal sample tolerance is strict. -/
theorem degree_lower_of_cosine (hd : d ≤ n) (hg : Harmonics (n-d) g) (hg0 : g 0 = 1)
    (hmass : 2*(∑ j ∈ Ico 1 n, |g (point (2*n) j)|) + |g (point (2*n) n)| ≤ 6) :
    d ≤ scalarDegree (2*n) := by
  by_contra! he
  have hn : 0 < n := by omega
  obtain ⟨a,ha,h⟩ := passes_min (2*n)
  let p (t : ℝ) := value a (cos t)
  have hp : Good (1/6) (2*n) p := coeff_good ha h
  have hrec := (Harmonics.of_coeff a).alternating_identity hg hg0 he hd
  obtain ⟨k,hk,hmax⟩ := exists_max_image (Ico 1 (2*n)) (fun j => |p (point (2*n) j)|)
    ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have hsmall := hp.2 k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  have hsum := (hg.reflected_mass hn).trans_le hmass
  apply lt_irrefl (1:ℝ)
  calc
    (1:ℝ) = |p 0| := by rw [hp.1,abs_one]
    _ = |∑ j ∈ Ico 1 (2*n), (-1:ℝ)^(j+1)*(p (point (2*n) j)*g (point (2*n) j))| :=
      congrArg abs hrec
    _ ≤ ∑ j ∈ Ico 1 (2*n), |(-1:ℝ)^(j+1)*(p (point (2*n) j)*g (point (2*n) j))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Ico 1 (2*n), |p (point (2*n) k)| * |g (point (2*n) j)| := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_neg_one_pow,one_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (hmax j hj) (abs_nonneg _)
    _ ≤ |p (point (2*n) k)| * 6 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ < 1 := (lt_div_iff₀ (by norm_num : (0:ℝ) < 6)).mp hsmall

/-- The primal checks on just half the grid give an upper bound. -/
theorem degree_upper_of_cosine (hf : Harmonics d f) (hf0 : f 0 = 1)
    (hs : ∀ j, 1 ≤ j → j ≤ n → |f (point (2*n) j)| < 1/6) :
    scalarDegree (2*n) ≤ d := by
  apply Nat.sInf_le (s := {e | Passes (2*n) e})
  refine passes_of_good hf ⟨hf0,?_⟩
  intro j hj hu
  by_cases h : j ≤ n
  · exact hs j hj h
  rw [← reflect hf hu]
  exact hs _ (by omega) (by omega)

/-- Paired half-grid checks determine the least passing degree. -/
theorem degree_of_cosine_pair (hd : d ≤ n)
    (hf : Harmonics d f) (hf0 : f 0 = 1)
    (hs : ∀ j, 1 ≤ j → j ≤ n → |f (point (2*n) j)| < 1/6)
    (hg : Harmonics (n-d) g) (hg0 : g 0 = 1)
    (hmass : 2*(∑ j ∈ Ico 1 n, |g (point (2*n) j)|) + |g (point (2*n) n)| ≤ 6) :
    scalarDegree (2*n) = d :=
  le_antisymm (degree_upper_of_cosine hf hf0 hs) (degree_lower_of_cosine hd hg hg0 hmass)

/-- A pair on one grid gives a bracket of width 3/(2n) for the limit. -/
theorem fraction_of_cosine_pair (hd : 1 ≤ d) (hu : d ≤ n)
    (hf : Harmonics d f) (hf0 : f 0 = 1)
    (hs : ∀ j, 1 ≤ j → j ≤ n → |f (point (2*n) j)| < 1/6)
    (hg : Harmonics (n-d) g) (hg0 : g 0 = 1)
    (hmass : 2*(∑ j ∈ Ico 1 n, |g (point (2*n) j)|) + |g (point (2*n) n)| ≤ 6) :
    (2*(d:ℝ)-2)/(2*n) ≤ fraction ∧ fraction ≤ (2*(d:ℝ)+1)/(2*n) := by
  have h := fraction_bounds (show 0 < 2*n by omega)
  rw [degree_of_cosine_pair hu hf hf0 hs hg hg0 hmass,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

/-- The verifier supplies an exact positive scaled value at zero and
integer upper bounds on the absolute unnormalized samples. -/
structure EnclosesCosine (n : ℕ) (unit : ℤ) (c : Fin (d+1) → ℤ) (b : ℕ → ℤ) : Prop where
  dc_pos : 0 < unit * ∑ i, c i
  upper : ∀ j, 1 ≤ j → j ≤ n →
    |(unit:ℝ) * ∑ i, (c i:ℝ)*cos (i.val*point (2*n) j)| ≤ (b j:ℝ)

variable {unit : ℤ} {c : Fin (d+1) → ℤ} {b : ℕ → ℤ}

/-- A uniform error bound on signed outputs gives the verifier's
absolute enclosures by adding the error after taking absolute values. -/
theorem EnclosesCosine.of_error {v : ℕ → ℤ} {E : ℤ} (hdc : 0 < unit * ∑ i, c i)
    (he : ∀ j, 1 ≤ j → j ≤ n →
      |(unit:ℝ) * (∑ i, (c i:ℝ)*cos (i.val*point (2*n) j)) - (v j:ℝ)| ≤ (E:ℝ)) :
    EnclosesCosine n unit c (fun j => |v j| + E) := by
  refine ⟨hdc,fun j hj hu => ?_⟩
  rw [Int.cast_add,Int.cast_abs,add_comm _ (E:ℝ)]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (he j hj hu))

private theorem EnclosesCosine.normalize (h : EnclosesCosine n unit c b) :
    ∃ p, Harmonics d p ∧ p 0 = 1 ∧
      ∀ j, 1 ≤ j → j ≤ n → |p (point (2*n) j)| * ↑(unit * ∑ i, c i) ≤ (b j:ℝ) := by
  let dc : ℝ := ↑(unit * ∑ i, c i)
  have hdc : 0 < dc := Int.cast_pos.mpr h.dc_pos
  let P (t : ℝ) := (unit:ℝ) * ∑ i, (c i:ℝ)*cos (i.val*t)
  have hp : Harmonics d P := (Harmonics.sum univ
    (fun i : Fin (d+1) => fun t => (c i:ℝ)*cos (i.val*t))
    (fun i _ => (Harmonics.wave i.val (by omega)).scale (c i))).scale unit
  have h0 : P 0 = dc := by simp [P,dc]
  refine ⟨fun t => dc⁻¹*P t,hp.scale _,?_,?_⟩
  · simp only [h0,inv_mul_cancel₀ hdc.ne']
  intro j hj hu
  change |dc⁻¹*P (point (2*n) j)| * dc ≤ (b j:ℝ)
  rw [inv_mul_eq_div,abs_div,abs_of_pos hdc,div_mul_cancel₀ _ hdc.ne']
  exact h.upper j hj hu

/-- Integer comparisons suffice once the pointwise enclosures are
proved. The lengths fix the support of both signed coefficient vectors. -/
theorem degree_fraction_of_integer_pair (hd : 1 ≤ d) (hu : d ≤ n)
    {q : Fin (n-d+1) → ℤ} {w : ℕ → ℤ}
    (hp : EnclosesCosine n unit c b) (hq : EnclosesCosine n unit q w)
    (hs : ∀ j, 1 ≤ j → j ≤ n → 6*b j < unit * ∑ i, c i)
    (hmass : 2*(∑ j ∈ Ico 1 n, w j) + w n ≤ 6*(unit * ∑ i, q i)) :
    scalarDegree (2*n) = d ∧
      (2*(d:ℝ)-2)/(2*n) ≤ fraction ∧ fraction ≤ (2*(d:ℝ)+1)/(2*n) := by
  obtain ⟨f,hf,hf0,hb⟩ := hp.normalize
  obtain ⟨g,hg,hg0,hw⟩ := hq.normalize
  have hsmall (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : |f (point (2*n) j)| < 1/6 := by
    apply lt_of_mul_lt_mul_right _ (Int.cast_pos.mpr hp.dc_pos : (0:ℝ) < _).le
    have h : 6*(b j:ℝ) < ↑(unit * ∑ i, c i) := by exact_mod_cast hs j hj hjn
    exact (hb j hj hjn).trans_lt (by linarith only [h])
  have hsum : 2*(∑ j ∈ Ico 1 n, |g (point (2*n) j)|) + |g (point (2*n) n)| ≤ 6 := by
    apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr hq.dc_pos : (0:ℝ) < _)
    rw [add_mul,mul_assoc,Finset.sum_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
      hw j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le) (by norm_num : (0:ℝ) ≤ 2))
      (hw n (by omega) le_rfl)).trans ?_
    exact_mod_cast hmass
  exact ⟨degree_of_cosine_pair hu hf hf0 hsmall hg hg0 hsum,
    fraction_of_cosine_pair hd hu hf hf0 hsmall hg hg0 hsum⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
