import Mhd.Certificates.Polynomial.SignedMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Changing the sample count

A cosine polynomial can be dilated to a larger grid or averaged over the
preimages of a smaller grid. Averaging keeps precisely the frequencies
divisible by the dilation factor. We use real cosine sums throughout.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Finset
open Mhd.Certificates.Polynomial.SignedMoments

variable {m n d e k : ℕ} {f g : ℝ → ℝ}

/-- Finite cosine sums with a specified frequency ceiling. -/
inductive Harmonics (d : ℕ) : (ℝ → ℝ) → Prop
  | wave (k : ℕ) (h : k ≤ d) : Harmonics d (fun t => cos (k*t))
  | add {f g : ℝ → ℝ} (hf : Harmonics d f) (hg : Harmonics d g) :
      Harmonics d (fun t => f t+g t)
  | scale (a : ℝ) {f : ℝ → ℝ} (hf : Harmonics d f) : Harmonics d (fun t => a*f t)

namespace Harmonics

theorem const (d : ℕ) (a : ℝ) : Harmonics d (fun _ => a) := by
  simpa using (wave 0 (Nat.zero_le d)).scale a

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Harmonics d (F i)) : Harmonics d (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const d 0
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem diff (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) :
    Harmonics d (fun t => cos (((i:ℝ)-j)*t)) := by
  rcases le_total j i with h|h
  · simpa [Nat.cast_sub h] using wave (i-j) (show i-j ≤ d by omega)
  convert wave (j-i) (show j-i ≤ d by omega) using 1
  funext t
  rw [Nat.cast_sub h,← cos_neg]
  congr 1
  ring

theorem mul (hf : Harmonics d f) (hg : Harmonics e g) :
    Harmonics (d+e) (fun t => f t*g t) := by
  induction hf with
  | add _ _ u v => simpa only [add_mul] using u.add v
  | scale a _ u => simpa only [mul_assoc] using u.scale a
  | wave i hi =>
    induction hg with
    | add _ _ u v => simpa only [mul_add] using u.add v
    | scale a _ u => simpa only [mul_left_comm a] using u.scale a
    | wave j hj =>
      have h := (wave (i+j) (Nat.add_le_add hi hj)).add
        (diff i j (by omega) (by omega))
      convert h.scale (1/2) using 1
      funext t
      rw [Nat.cast_add,add_mul,sub_mul,cos_add,cos_sub]
      ring

theorem dilate (hf : Harmonics d f) (n : ℕ) : Harmonics (d*n) (fun t => f (n*t)) := by
  induction hf with
  | add _ _ u v => exact u.add v
  | scale a _ u => exact u.scale a
  | wave i hi => simpa only [Nat.cast_mul,mul_assoc] using wave (i*n) (Nat.mul_le_mul_right n hi)

theorem of_coeff (a : Coeff d) : Harmonics d (fun t => value a (cos t)) := by
  have power (j : ℕ) (h : j ≤ d) : Harmonics d (fun t => cos t ^ j) := by
    clear a
    induction j generalizing d with
    | zero => simpa using const d 1
    | succ j ih =>
      have h' := (ih (d := d-1) (by omega)).mul (wave 1 le_rfl)
      simpa [show d-1+1 = d by omega,pow_succ] using h'
  exact sum univ (fun i t => a i * cos t ^ i.val)
    fun i _ => (power i.val (by omega)).scale (a i)

open Polynomial Polynomial.Chebyshev

theorem of_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    Harmonics d (fun t => p.eval (cos t)) := by
  convert Harmonics.of_coeff (d := d) (fun i => p.coeff i.val) using 1
  funext t
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),← Fin.sum_univ_eq_sum_range]
  rfl

theorem as_polynomial (hf : Harmonics d f) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval (cos t) = f t := by
  induction hf with
  | wave k hk =>
    refine ⟨T ℝ k,by simpa [natDegree_T] using hk,?_⟩
    intro t
    rw [T_real_cos,Int.cast_natCast]
  | add _ _ u v =>
    obtain ⟨p,hp,a⟩ := u
    obtain ⟨q,hq,b⟩ := v
    exact ⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),by simp [a,b]⟩
  | scale a _ u =>
    obtain ⟨p,hp,b⟩ := u
    exact ⟨Polynomial.C a*p,(natDegree_C_mul_le _ _).trans hp,by simp [b]⟩

theorem to_coeff (hf : Harmonics d f) : ∃ a : Coeff d, ∀ t, value a (cos t) = f t := by
  obtain ⟨p,hp,h⟩ := hf.as_polynomial
  refine ⟨fun i => p.coeff i.val,fun t => ?_⟩
  rw [← h t,eval_eq_sum_range' (Nat.lt_succ_of_le hp),← Fin.sum_univ_eq_sum_range]
  rfl

end Harmonics

def fold (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := ∑ j ∈ range n, f ((t + j*(2*π))/n)

theorem fold_wave (hn : 0 < n) (k : ℕ) (t : ℝ) :
    fold n (fun x => cos (k*x)) t =
      if n ∣ k then n*cos ((k/n:ℕ)*t) else 0 := by
  unfold fold
  split
  · next h =>
      obtain ⟨q,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hn]
      have e (j : ℕ) : (↑(n*q):ℝ)*((t+j*(2*π))/n) = q*t+↑(q*j)*(2*π) := by
        push_cast
        field_simp
      simp only [e,cos_add_nat_mul_two_pi,sum_const,card_range,nsmul_eq_mul]
  next h =>
    let a := (k:ℝ)*π/n
    have ha : sin a ≠ 0 := by
      intro hs
      obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp hs
      unfold a at hz
      rw [eq_div_iff (by positivity)] at hz
      have hz' : (k:ℝ) = n*z := by
        apply mul_right_cancel₀ pi_pos.ne'
        linarith only [hz]
      exact h (Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast hz'⟩)
    let b (j : ℕ) := sin (k*((t+j*(2*π))/n)-a)
    have step (j : ℕ) :
        2*sin a*cos (k*((t+j*(2*π))/n)) = b (j+1) - b j := by
      unfold b
      rw [show (k:ℝ)*((t+↑(j+1)*(2*π))/n)-a = k*((t+j*(2*π))/n)+a by
        unfold a; push_cast; ring,sin_add,sin_sub]
      ring
    have last : b n = b 0 := by
      unfold b
      rw [show (k:ℝ)*((t+n*(2*π))/n)-a = k*((t+↑(0:ℕ)*(2*π))/n)-a+k*(2*π) by
        push_cast; field_simp; ring,sin_add_nat_mul_two_pi]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ha)
    rw [Finset.mul_sum]
    simp only [step,sum_range_sub,last,sub_self,mul_zero]

theorem Harmonics.folded (hf : Harmonics d f) (hn : 0 < n) :
    Harmonics (d/n) (fold n f) := by
  induction hf with
  | wave k hk =>
    simp_rw [show fold n (fun x => cos (k*x)) =
      (fun t => if n ∣ k then n*cos ((k/n:ℕ)*t) else 0) from funext (fold_wave hn k)]
    by_cases h : n ∣ k
    · simpa [h] using (wave (k/n) (Nat.div_le_div_right hk)).scale n
    simpa [h] using const (d/n) 0
  | add _ _ u v =>
    unfold fold
    simpa only [fold,sum_add_distrib] using u.add v
  | scale a _ u =>
    unfold fold
    simpa only [fold,← Finset.mul_sum] using u.scale a

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
