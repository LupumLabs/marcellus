import Max.Hypotheses.PolyMax.Realization.Tight
import Max.Hypotheses.PolyMax.Witness
import Max.Hypotheses.PolyMax.Index.Reduction

/-! # Certified lower bounds for Polynomial Maxwell

The signed example forces at least cubic growth, even for the exact
integer certificate formulation. All lower bounds count distinct roots.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {D N m : ℕ} {p : Fin N → Space} {q : Fin N → ℝ}

/-- The finite checker witnesses the selected roots. Finiteness and
regularity of the entire equilibrium set are separate conclusions. -/
structure SphericalCertificate (C : Certificate N m) : Prop where
  valid : C.Valid
  sphere : ∃ a : ℕ, 0 < a ∧ ∀ i, ‖latticeSite (C.sites i)‖ = (a : ℝ)
  mass : ∑ i, C.charges i ≠ 0
  finite : {x | Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x}.Finite
  regular : ∀ x, Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x →
    Nondegenerate (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x

theorem RegularWeights.certificate [NeZero N] (w : RegularWeights p q) (sites : RationalSites p)
    (count : m ≤ {x | Equilibrium p q x}.ncard) :
    ∃ C : Certificate N m, IntegerModel C p q ∧ SphericalCertificate C := by
  obtain ⟨C, model⟩ :=
    integer_of_count sites.inj w.nonzero sites.rational w.rational w.finite w.regular count
  exact ⟨C, model, model.valid, model.sphere sites.unit, model.mass w.mass,
    model.finite w.finite, model.regular w.regular⟩

theorem positive_certificate (hd : 3 ≤ D) (size : positiveSize D ≤ N) :
    ∃ C : Certificate N (positiveCount N D), SphericalCertificate C ∧ ∀ i, 0 < C.charges i := by
  have four := (positiveSize_four hd).trans size
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨_, _, sites, w, pos, _, count⟩ := positive_example hd size zero_lt_one
  obtain ⟨C, model, cert⟩ := w.certificate sites count
  exact ⟨C, cert, model.positive pos⟩

/-- The two common poles and the phase choice save four sites. -/
theorem tight_certificate (hd : 3 ≤ D) (size : 4*D ≤ N+4) :
    ∃ C : Certificate N (2 * clusterSize D), SphericalCertificate C ∧
      ((∃ i, 0 < C.charges i) ∧ ∃ i, C.charges i < 0) := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨_, sites, _, all⟩ := tight_example hd size (1/2) (by norm_num) (by norm_num)
  obtain ⟨_, w, mixed, _, _, count⟩ := all Set.univ Set.univ Filter.univ_mem Filter.univ_mem
  obtain ⟨C, model, cert⟩ := w.certificate sites count
  exact ⟨C, cert, model.both_signs mixed⟩

theorem signed_certificate (hd : 3 ≤ D) (size : 4*D ≤ N) :
    ∃ C : Certificate N (2 * clusterSize D), SphericalCertificate C ∧
      ((∃ i, 0 < C.charges i) ∧ ∃ i, C.charges i < 0) :=
  tight_certificate hd (by omega)

theorem tight_lower {B : ℕ → ℕ} (bound : IsolatedBound B) (hd : 3 ≤ D) (size : 4*D ≤ N+4) :
    2 * clusterSize D ≤ B N := by
  obtain ⟨_, cert, _⟩ := tight_certificate hd size
  exact cert.valid.le bound

/-- An explicit finite-size obstruction. No degree rounding occurs in
the count itself. -/
theorem signed_lower {B : ℕ → ℕ} (bound : IsolatedBound B) (hd : 3 ≤ D) (size : 4*D ≤ N) :
    2 * clusterSize D ≤ B N := by
  exact tight_lower bound hd (by omega)

theorem cluster_identity (u : ℕ) :
    (4*(u+1))^3 = 96 * (2 * clusterSize (u+2)) + 16 * (4*(u+1)) := by
  have div : 3 ∣ (u+2)*(u+1)*u := by
    rcases (show 3 ∣ u ∨ 3 ∣ u+1 ∨ 3 ∣ u+2 by omega) with h | h | h
    · exact dvd_mul_of_dvd_right h _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  have h : 3 * clusterSize (u+2) = (u+2)*(u+1)*u := by
    simpa only [clusterSize, Nat.add_sub_cancel, show u+2-1 = u+1 by omega] using
      Nat.mul_div_cancel' div
  calc
    _ = 64 * ((u+2)*(u+1)*u) + 16 * (4*(u+1)) := by ring
    _ = _ := by rw [← h]; ring

/-- The last complete block of four sites retains a linear correction. -/
theorem cubic_linear {B : ℕ → ℕ} (bound : IsolatedBound B) (N : ℕ) :
    (N-3)^3 ≤ 96 * B N + 16*N := by
  by_cases small : N < 8
  · interval_cases N <;> norm_num
  let u := N/4-1
  have lower := tight_lower bound (show 3 ≤ u+2 by unfold u; omega)
    (by unfold u; omega : 4*(u+2) ≤ N+4)
  have width : N-3 ≤ 4*(u+1) := by unfold u; omega
  have width' : 4*(u+1) ≤ N := by unfold u; omega
  exact (Nat.pow_le_pow_left width 3).trans ((cluster_identity u).le.trans (by omega))

/-- An all-size bound retaining the leading coefficient 1/96. -/
theorem cubic_lower {B : ℕ → ℕ} (bound : IsolatedBound B) (N : ℕ) :
    (N - 11)^3 ≤ 96 * B N := by
  by_cases small : N ≤ 11
  · simp [Nat.sub_eq_zero_of_le small]
  have eq : N-3 = N-11+8 := by omega
  have width : (N-11)^3 + 16*N ≤ (N-3)^3 := by
    rw [eq]
    have h : N = (N-11)+11 := by omega
    nlinarith
  exact Nat.le_of_add_le_add_right (width.trans (cubic_linear bound N))

theorem exponent_ge_three {C d : ℕ} (bound : IsolatedBound (fun n => C * n^d)) : 3 ≤ d := by
  by_contra! low
  let n := 768*C + 22
  have hn : 22 ≤ n := by unfold n; omega
  have power : n^d ≤ n^2 := Nat.pow_le_pow_right (by omega) (by omega)
  have upper := (cubic_lower bound n).trans (Nat.mul_le_mul_left 96 (Nat.mul_le_mul_left C power))
  have width : n ≤ 2*(n-11) := by omega
  have impossible : n^3 < n^3 := calc
    _ ≤ (2*(n-11))^3 := Nat.pow_le_pow_left width 3
    _ = 8 * (n-11)^3 := by ring
    _ ≤ 8 * (96 * (C * n^2)) := Nat.mul_le_mul_left _ upper
    _ = 768*C * n^2 := by ring
    _ < n * n^2 := Nat.mul_lt_mul_of_pos_right (by unfold n; omega) (by positivity)
    _ = n^3 := by ring
  exact (lt_irrefl _ impossible)

theorem minority_exponent_ge_three {C d : ℕ}
    (bound : Index.MinorityBound (fun n => C * n^d)) : 3 ≤ d := by
  have lifted : IsolatedBound (fun n => (2*C + 1) * n^(max 1 d)) := by
    intro n hn p q hp hq S sub
    have h := bound.isolated n hn p q hp hq S sub
    have a : n^d ≤ n^(max 1 d) := Nat.pow_le_pow_right hn (le_max_right _ _)
    have b : n ≤ n^(max 1 d) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hn (le_max_left 1 d)
    change S.card ≤ (2*C + 1) * n^(max 1 d)
    rw [add_mul, one_mul, mul_assoc]
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C a))
      ((Nat.sub_le n 1).trans b))
  have := exponent_ge_three lifted
  omega

end
end Max.Hypotheses.PolyMax.Realization
