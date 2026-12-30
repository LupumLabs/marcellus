import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesLower

/-! # Quantitative interpolation for bounded shifts

The coefficients are in increasing order. Removing an observation
from the grid replaces the polynomial by a divided difference.
Each reduction costs at most four times the reciprocal spacing, with
no division by the polynomial's leading coefficient.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftHorner

open Finset
set_option autoImplicit false
noncomputable section

def eval : List ℝ → ℝ → ℝ
  | [],_ => 0
  | a::s,x => a + x * eval s x

def change (b : ℝ) : List ℝ → List ℝ
  | [] => []
  | a::s => eval (a::s) b :: change b s

theorem length (s : List ℝ) (b : ℝ) : (change b s).length = s.length := by
  induction s <;> simp [change, *]

theorem difference (s : List ℝ) (a x b : ℝ) :
    eval (a::s) x - eval (a::s) b = (x-b) * eval (change b s) x := by
  induction s generalizing a with
  | nil => simp [eval,change]
  | cons c s ih =>
    conv_lhs => lhs; rw [eval]
    conv_lhs => rhs; rw [eval]
    conv_rhs => rhs; rw [change,eval]
    linear_combination x * ih c

theorem first {b M : ℝ} {s : List ℝ} (nonneg : 0 ≤ M)
    (cap : ∀ z ∈ change b s, |z| ≤ M) : |eval s b| ≤ M := by
  cases s with
  | nil => simpa [eval] using nonneg
  | cons a s => exact cap _ (by rw [change]; exact List.mem_cons_self)

theorem recover {s : List ℝ} {b M : ℝ} (small : |b| ≤ 1) (pos : 0 ≤ M)
    (cap : ∀ z ∈ change b s, |z| ≤ M) : ∀ z ∈ s, |z| ≤ 2*M := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have r := first pos cap
    rw [change] at cap
    have tail (z) (hz : z ∈ change b s) := cap z (List.mem_cons_of_mem _ hz)
    intro z hz
    rcases List.mem_cons.mp hz with e | h
    · subst z
      rw [show a = eval (a::s) b - b * eval s b by rw [eval]; ring]
      apply (abs_sub ..).trans
      rw [abs_mul]
      exact (add_le_add r (mul_le_mul small (first pos tail)
        (abs_nonneg _) zero_le_one)).trans_eq (by ring)
    exact ih tail _ h

variable {ι : Type} [DecidableEq ι] {v : ι → ℝ} {R A : ℝ}
  {S : Finset ι} {f : List ℝ}

theorem next (pos : 1 ≤ R) (sep : ∀ i j, i ≠ j → 1 ≤ R * |v i-v j|)
    (cap : ∀ i ∈ S, |eval f (v i)| ≤ A) {a : ℝ} {s : List ℝ} (eq : f = a::s)
    {j : ι} (hj : j ∈ S) :
    ∀ i ∈ S.erase j, |eval (change (v j) s) (v i)| ≤ 2*R*A := by
  subst f
  intro i hi
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  have h := (abs_sub ..).trans (add_le_add (cap _ mem) (cap _ hj))
  rw [difference,abs_mul] at h
  refine (le_mul_of_one_le_left (abs_nonneg _) (sep i j ne)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ R)).trans_eq (by ring)

theorem interpolate (pos : 1 ≤ R) (small : ∀ i, |v i| ≤ 1)
    (sep : ∀ i j, i ≠ j → 1 ≤ R * |v i-v j|) (live : f.length ≤ S.card)
    (cap : ∀ i ∈ S, |eval f (v i)| ≤ A) :
    ∀ z ∈ f, |z| ≤ (4*R)^(f.length-1)*A := by
  have rp : 0 < R := by linarith
  induction f using WellFounded.induction (measure List.length).wf generalizing S A with
  | h f ih =>
    cases f with
    | nil => simp
    | cons a s =>
      obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by simp) live)
      have lo := (abs_nonneg _).trans (cap _ hj)
      by_cases empty : s = []
      · subst s
        simpa [eval] using cap _ hj
      have len := List.length_pos_iff.mpr empty
      have reduced := ih (change (v j) s) (by
        change (change (v j) s).length < (a::s).length
        simp [length])
        (S := S.erase j) (A := 2*R*A) (by rw [length,card_erase_of_mem hj]; simp at live; omega)
        (next pos sep cap rfl hj)
      rw [length] at reduced
      have scale : (4*R)^(s.length-1) * (2*R*A) * 2 = (4*R)^s.length*A := by
        conv_rhs => rw [show s.length = s.length-1+1 by omega,pow_succ]
        ring
      have fee : A ≤ (4*R)^(s.length-1) * (2*R*A) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left lo (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by linarith)) (by linarith))
      simp only [List.length_cons,Nat.add_sub_cancel,← scale]
      intro z hz
      rcases List.mem_cons.mp hz with e|h
      · subst z
        rw [show a = eval (a::s) (v j) - v j * eval s (v j) by rw [eval]; ring]
        apply (abs_sub ..).trans
        rw [abs_mul]
        exact (add_le_add ((cap j hj).trans fee)
          (mul_le_mul (small j) (first (by positivity) reduced)
            (abs_nonneg _) zero_le_one)).trans_eq (by ring)
      exact (recover (small j) (by positivity) reduced _ h).trans_eq (mul_comm ..)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftHorner
