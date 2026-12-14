import Mhd.Certificates.FFT.Transform

/-! Zero-padded integer inputs and uniform absolute bounds for real samples. -/

namespace Mhd.Certificates.FFT

open Finset

/-- Sum without allocating a range or a list of summands. -/
def sumRange (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  n.fold (fun i _ s => s + f i) 0

theorem sumRange_eq (n : ℕ) (f : ℕ → ℤ) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sum_range_succ,← ih]; simp only [sumRange,Nat.fold_succ]

structure Spectrum where
  values : Array (ℤ × ℤ)
  error : ℤ

/-- Zero-pad to the transform length. Soundness requires the support to fit. -/
def Plan.evaluate (p : Plan) (c : Array ℤ) : Spectrum :=
  ⟨p.run (fun i => c.getD i 0), p.error (sumRange c.size fun i => |c.getD i 0|)⟩

def Spectrum.bound (s : Spectrum) (j : ℕ) : ℤ :=
  |(s.values.getD j 0).1| + s.error

private theorem sum_support {α : Type} [AddCommMonoid α] {c : Array ℤ} {n : ℕ}
    (h : c.size ≤ n) (f : ℕ → ℤ → α) (hz : ∀ i, f i 0 = 0) :
    ∑ i ∈ range n, f i (c.getD i 0) = ∑ i ∈ range c.size, f i (c.getD i 0) := by
  rw [← sum_range_add_sum_Ico _ h]
  rw [sum_eq_zero (s := Ico c.size n) _,add_zero]
  intro i hi
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (mem_Ico.mp hi).1]
  exact hz i

/-- Error against the unpadded, unnormalized cosine polynomial. -/
theorem evaluate_spec {u : ℤ} {k : ℕ} {c : Array ℤ} (hu : 0 < u) (hc : c.size ≤ 2^k)
    {j : ℕ} (hj : j < 2^k) :
    let s := (plan u k).evaluate c
    |(u:ℝ) * (∑ i ∈ range c.size, (c.getD i 0:ℝ)*Real.cos (i*phase k j)) -
      ((s.values.getD j 0).1:ℝ)| ≤ (s.error:ℝ) := by
  have hm : mass k (fun i => c.getD i 0) = sumRange c.size (fun i => |c.getD i 0|) := by
    rw [sumRange_eq]
    exact sum_support hc (fun _ x => |x|) (fun _ => abs_zero)
  have h := (plan_spec hu k _ hm.le j hj).1
  rw [fourier,Complex.re_sum] at h
  simp only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,wave] at h
  rw [sum_support hc (fun i x => (x:ℝ)*Real.cos (i*phase k j)) (by simp)] at h
  exact h

end Mhd.Certificates.FFT
