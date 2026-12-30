import Max.Hypotheses.PolyMax.Axial
import Max.Hypotheses.PolyMax.Challenge.Envelope
import Max.Hypotheses.PolyMax.Challenge.Gluing.Maximum
import Max.Hypotheses.PolyMax.Challenge.Parity

/-! # A finite search interval for the extremal count

At the largest multiple of four below n the spherical construction
provides an even lower bound. Parity gains one more point, then
insertion accounts for the leftover sites. Small arrays can do
better by gluing five-site examples.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Decision

open Realization

set_option autoImplicit false

variable {n : ℕ}

def spherical (n : ℕ) : ℕ :=
  if 8 ≤ n then 2 * clusterSize (n/4 + 1) + 1 + n%4 else 0

def lower (n : ℕ) : ℕ := max (n-1 + 20*((n-1)/4)) (spherical n)

def upper (n : ℕ) : ℕ :=
  if n ≤ 2 then n-1 else
  min (2^n * Sheet.cubic n / 16) (Sheet.Parity.budget n - 2^(n-2) * (n+1))

theorem spherical_le (n : ℕ) : spherical n ≤ maxCount n := by
  unfold spherical
  split
  · have tight : IsolatedBound maxCount :=
      (bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr fun _ _ => le_rfl)
    have h := tight_lower (N := 4*(n/4)) (D := n/4+1) tight (by omega) (by omega)
    have parity := maxCount_parity (show 0 < 4*(n/4) by omega)
    have more := maxCount_insertions (m := 4*(n/4)) (n := n) (by omega) (by omega)
    omega
  exact Nat.zero_le _

theorem lower_le (hn : 0 < n) : lower n ≤ maxCount n :=
  max_le (maxCount_linear hn) (spherical_le n)

private theorem at_two : maxCount 2 ≤ 1 := by
  obtain ⟨p,_,hp,_,_,size⟩ := maxCount_certified 0 (by decide : 0 < 2)
  have col : Collinear ℝ (Set.range (sites p)) := by
    refine (collinear_pair ℝ (sites p 0) (sites p 1)).subset ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp
  have sub := le_isolated (equilibria (charges p) (sites p)) fun x hx => ⟨hx,hp.regular x hx⟩
  have le := (Set.encard_mono sub).trans
    (collinear_isolated_encard (by decide) hp.injective hp.active col)
  rw [size,ENat.coe_le_coe] at le
  exact le.trans (by decide)

theorem le_upper (hn : 0 < n) : maxCount n ≤ upper n := by
  unfold upper
  split
  · have prior : maxCount 1 < maxCount 2 := maxCount_lt_succ (by decide : 0 < 1)
    have := at_two
    interval_cases n <;> omega
  have h := (corrected_window hn).2
  have p := parity_bound hn
  exact le_min (by omega) (by omega)

end Max.Hypotheses.PolyMax.Challenge.Decision
