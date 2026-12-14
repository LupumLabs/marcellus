import Mhd.Certificates.FFT.Butterfly
import Mhd.Certificates.FFT.Fourier
import Mhd.Certificates.FFT.Twiddle

/-!
# Fixed-point positive-sign Fourier transform

One table per stage, shared by all blocks and all inputs using a plan.
Even and odd coefficient streams implement the input permutation. Each
butterfly writes its sum and difference to the two output halves.
-/

namespace Mhd.Certificates.FFT

/-- The error budget takes an upper bound on the input ℓ¹ mass. -/
structure Plan where
  run : (ℕ → ℤ) → Array (ℤ × ℤ)
  error : ℤ → ℤ

private def width (table : Array ((ℤ × ℤ) × ℤ)) :=
  table.foldl (fun w t => max w t.2) 0

private theorem twiddle_width_le {u : ℤ} {k j : ℕ} (hj : j < 2^k) :
    (twiddle u k j).2 ≤ width (table u k) := by
  let t := table u k
  have h : ∀ i, (hi : i < t.size) → t[i].2 ≤ width t := by
    suffices ∀ i, (hi : i < t.size) → i < t.size → t[i].2 ≤ width t from
      fun i hi => this i hi hi
    apply Array.foldl_induction (as := t)
      (fun n w => ∀ i, (hi : i < t.size) → i < n → t[i].2 ≤ w)
    · intros; omega
    intro l w ih i hi il
    by_cases h : i = l.val
    · subst i; exact le_max_right _ _
    exact le_max_of_le_left (ih i hi (by omega))
  simpa [t,table_eq] using h j (by simpa [t,table_eq] using hj)

private def merge (u : ℤ) (k : ℕ) (table : Array ((ℤ × ℤ) × ℤ))
    (a b : Array (ℤ × ℤ)) : Array (ℤ × ℤ) :=
  let pairs := Array.ofFn fun j : Fin (2^k) =>
    butterfly u (table.getD j 0).1 (a.getD j 0) (b.getD j 0)
  pairs.map Prod.fst ++ pairs.map Prod.snd

/-- Prepare a transform of length 2^k. A positive scale is required for soundness. -/
def plan (u : ℤ) : ℕ → Plan
  | 0 => ⟨fun c => #[(u*c 0,0)], fun _ => 0⟩
  | k+1 =>
    let p := plan u k
    let t := table u k
    let w := width t
    ⟨fun c => merge u k t (p.run fun i => c (2*i)) (p.run fun i => c (2*i+1)),
     fun S => 3*p.error S + 2*w*S + 1⟩

private theorem merge_pair (u : ℤ) (k : ℕ) (a b : Array (ℤ × ℤ))
    {j : ℕ} (hj : j < 2^k) :
    let r := merge u k (table u k) a b
    let p := butterfly u (twiddle u k j).1 (a.getD j 0) (b.getD j 0)
    r.getD j 0 = p.1 ∧ r.getD (j+2^k) 0 = p.2 := by
  simp [merge,table_eq,Array.getD_eq_getD_getElem?,Array.getElem?_append,hj]

theorem run_size (u : ℤ) (k : ℕ) (c : ℕ → ℤ) :
    ((plan u k).run c).size = 2^k := by
  cases k <;> simp [plan,merge,pow_succ,mul_two]

private theorem mass_nonneg (k : ℕ) (c : ℕ → ℤ) : 0 ≤ mass k c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Every output component approximates the corresponding scaled direct sum.
The same mass bound holds down both branches since the supports partition. -/
theorem plan_spec {u S : ℤ} (hu : 0 < u) (k : ℕ) (c : ℕ → ℤ) (hc : mass k c ≤ S)
    (j : ℕ) (hj : j < 2^k) :
    Near u ((plan u k).error S) (fourier k c j) (((plan u k).run c).getD j 0) := by
  induction k generalizing c j with
  | zero =>
    rw [show j = 0 by simpa using hj,fourier_zero]
    simp [Near,plan,Array.getD]
  | succ k ih =>
    let a (i : ℕ) := c (2*i)
    let b (i : ℕ) := c (2*i+1)
    rw [mass_succ] at hc
    have ha : mass k a ≤ S := (le_add_of_nonneg_right (mass_nonneg k b)).trans hc
    have hb : mass k b ≤ S := (le_add_of_nonneg_left (mass_nonneg k a)).trans hc
    have pair (i : ℕ) (hi : i < 2^k) :
        let v := (plan u (k+1)).run c
        let E := (plan u (k+1)).error S
        Near u E (fourier (k+1) c i) (v.getD i 0) ∧
        Near u E (fourier (k+1) c (i+2^k)) (v.getD (i+2^k) 0) := by
      obtain ⟨hc₁,hc₂,hr,hi'⟩ := twiddle_spec hu hi
      have hw : ((twiddle u k i).2:ℝ) ≤ (width (table u k):ℝ) :=
        Int.cast_le.mpr (twiddle_width_le hi)
      have ht : Near u (width (table u k)) (wave (phase (k+1) i)) (twiddle u k i).1 :=
        ⟨hr.trans hw,hi'.trans hw⟩
      have hy := (fourier_le k b i).trans (Int.cast_le.mpr hb)
      have h := butterfly_spec hu hc₁ hc₂ ht (ih a ha i hi) (ih b hb i hi) hy
      obtain ⟨hl,hu'⟩ := merge_pair u k ((plan u k).run a) ((plan u k).run b) hi
      simp only [plan,fourier_add k c i,fourier_sub k c i]
      rw [hl,hu']
      exact h
    rw [pow_succ] at hj
    by_cases h : j < 2^k
    · exact (pair j h).1
    have e : j = j-2^k+2^k := by omega
    exact e.symm ▸ (pair (j-2^k) (by omega)).2

end Mhd.Certificates.FFT
