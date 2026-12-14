import Mhd.Certificates.FFT.Spectrum
import Mhd.Kyp.Hall.Locality.SampledCertificate

/-! Check paired integer cosine certificates on a power-of-two grid. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled

open Mhd.Certificates.FFT Finset

private def dc (u : ℤ) (c : Array ℤ) : ℤ :=
  u * sumRange c.size fun i => c.getD i 0

private def peak (n : ℕ) (s : Spectrum) : ℤ :=
  n.fold (fun i _ b => max b (s.bound (i+1))) 0

private def reflected (n : ℕ) (s : Spectrum) : ℤ :=
  2 * sumRange (n-1) (fun i => s.bound (1+i)) + s.bound n

/-- Check the lengths and exact normalizations before preparing the shared transform.
The half-grid has indices 1 through n, including Nyquist exactly once. -/
def checkFFT (n d : ℕ) (u : ℤ) (p q : Array ℤ) : Bool :=
  decide (0 < u ∧ 1 ≤ d ∧ d ≤ n ∧ p.size = d+1 ∧ q.size = n-d+1) &&
  decide (2^n.log2 = n ∧ 0 < dc u p ∧ 0 < dc u q) &&
  (let t := plan u (n.log2+1)
   decide (6 * peak n (t.evaluate p) < dc u p) &&
   decide (reflected n (t.evaluate q) ≤ 6 * dc u q))

private theorem bound_le_peak {j n : ℕ} (s : Spectrum) (hl : 1 ≤ j) (hu : j ≤ n) :
    s.bound j ≤ peak n s := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold peak
    rw [Nat.fold_succ]
    rcases hu.eq_or_lt with h|h
    · subst j; exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

private theorem dc_eq {c : Array ℤ} {d : ℕ} (u : ℤ) (hc : c.size = d+1) :
    dc u c = u * ∑ i : Fin (d+1), c.getD i 0 := by
  rw [dc,sumRange_eq,hc,sum_range]

/-- The fixed-point enclosures discharge all analytic sample hypotheses. -/
theorem encloses_fft {k n d : ℕ} {u : ℤ} {c : Array ℤ}
    (hu : 0 < u) (hn : 2^k = 2*n) (hd : d ≤ n) (hc : c.size = d+1)
    (h0 : 0 < u * ∑ i : Fin (d+1), c.getD i 0) :
    EnclosesCosine n u (d := d) (fun i => c.getD i 0) ((plan u k).evaluate c).bound := by
  have hn' := Nat.two_pow_pos k
  apply EnclosesCosine.of_error (v := fun j => (((plan u k).evaluate c).values.getD j 0).1)
    (E := ((plan u k).evaluate c).error) h0
  intro j _ hj
  have hθ : phase k j = point (2*n) j := by
    unfold phase point
    rw [← hn,Nat.cast_pow,Nat.cast_ofNat]
  have h := evaluate_spec (k := k) (c := c) (j := j) hu (by omega) (by omega)
  rw [hc,sum_range,hθ] at h
  exact h

/-- Acceptance implies both the exact discrete degree and the limiting bracket. -/
theorem degree_fraction_of_fft {n d : ℕ} {u : ℤ} {p q : Array ℤ}
    (h : checkFFT n d u p q = true) :
    scalarDegree (2*n) = d ∧
      (2*(d:ℝ)-2)/(2*n) ≤ fraction ∧ fraction ≤ (2*(d:ℝ)+1)/(2*n) := by
  simp only [checkFFT,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu,hd,hdn,hp,hq⟩,hn,hp0,hq0⟩,hmax,hsum⟩ := h
  have he : 2^(n.log2+1) = 2*n := by rw [pow_succ',hn]
  rw [dc_eq u hp] at hp0 hmax
  rw [dc_eq u hq] at hq0 hsum
  refine degree_fraction_of_integer_pair hd hdn (encloses_fft hu he hdn hp hp0)
    (encloses_fft hu he (Nat.sub_le n d) hq hq0) ?_ ?_
  · intro j hj hjn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound_le_peak _ hj hjn) (by decide)) hmax
  rw [sum_Ico_eq_sum_range]
  rwa [reflected,sumRange_eq] at hsum

end Mhd.Kyp.Hall.Model.Cycle.Sampled
