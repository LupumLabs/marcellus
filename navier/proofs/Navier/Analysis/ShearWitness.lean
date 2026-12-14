import Navier.Analysis.ShearFlow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite Fourier solutions attaining the shear readout

The three input waves do not form an invariant subspace. The two outgoing
streaks at vertical frequencies −1 and 3 are needed for the full equations.
-/

namespace Navier.Shear

set_option autoImplicit false
noncomputable section

private def zeroMode : Mode := ⟨0,0,0⟩

private def band (A u v w t : ℝ) (n : ℤ) : Mode :=
  let x := Real.exp (-t)
  if n = 0 then ⟨0,0,x*v⟩
  else if n = 2 then ⟨0,-2*(x^5*w),x^5*w⟩
  else if n = 1 then ⟨x^2*u - A/2*(x-x^2)*v - A/6*(x^2-x^5)*w,0,0⟩
  else if n = -1 then ⟨-A/2*(x-x^2)*v,0,0⟩
  else if n = 3 then ⟨-A/10*(x^5-x^10)*w,0,0⟩
  else zeroMode

private theorem band_dot (A u v w t : ℝ) (n : ℤ) :
    (band A u v w t n).v + n * (band A u v w t n).w = 0 := by
  unfold band
  split_ifs <;> simp_all [zeroMode]

private theorem band_deriv (A u v w t : ℝ) (n : ℤ) :
    let b := band A u v w
    let d : ℝ := -(1 + (n : ℝ)^2)
    HasDerivAt (fun s => (b s n).u)
      (d * (b t n).u - A / 2 * ((b t (n-1)).w + (b t (n+1)).w)) t ∧
    HasDerivAt (fun s => (b s n).v) (d * (b t n).v) t ∧
    HasDerivAt (fun s => (b s n).w) (d * (b t n).w) t := by
  have e := (hasDerivAt_id' t).neg.exp
  have e₂ := e.pow 2
  have e₅ := e.pow 5
  have e₁₀ := e.pow 10
  have z := hasDerivAt_const t (0 : ℝ)
  by_cases hn : n = 0 ∨ n = 2 ∨ n = 1 ∨ n = -1 ∨ n = 3
  · rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [band, zeroMode] <;> try exact z
    · convert! e.mul_const v using 1
      simp
    · convert! (e₅.mul_const w).const_mul (-2) using 1 <;>
        norm_num [Pi.pow_apply, Pi.sub_apply]
      ring
    · convert! e₅.mul_const w using 1
      norm_num [Pi.pow_apply, Pi.sub_apply]
      ring
    · convert! ((e₂.mul_const u).sub (((e.sub e₂).const_mul (A/2)).mul_const v)).sub
        (((e₂.sub e₅).const_mul (A/6)).mul_const w) using 1
      norm_num [Pi.pow_apply, Pi.sub_apply]
      ring
    · convert! ((e.sub e₂).const_mul (-A/2)).mul_const v using 1
      norm_num [Pi.pow_apply, Pi.sub_apply]
      ring
    · convert! ((e₅.sub e₁₀).const_mul (-A/10)).mul_const w using 1
      norm_num [Pi.pow_apply, Pi.sub_apply]
      ring
  · have away (m : ℤ) (h₀ : m ≠ 0) (h₂ : m ≠ 2) : (band A u v w t m).w = 0 := by
      unfold band
      split_ifs <;> simp_all [zeroMode]
    have empty (s : ℝ) : band A u v w s n = zeroMode := by
      unfold band
      split_ifs <;> first | rfl | omega
    simp only [empty, away (n-1) (by omega) (by omega), away (n+1) (by omega) (by omega)]
    simpa [zeroMode] using z

/-- Real paired waves, initialized by the streak and the two vertical velocities. -/
def packet (A u v w : ℝ) : Flow where
  re t k := if k.1 = 0 then
    if k.2.1 = 1 then band A u v w t k.2.2
    else if k.2.1 = -1 then band A u v w t (-k.2.2)
    else zeroMode
    else zeroMode
  im _ _ := zeroMode

private theorem packet_real (A u v w T : ℝ) : Evolves A (packet A u v w).re T := by
  constructor
  · rintro t _ ⟨a,b,c⟩
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 1
      · subst b
        simpa [Mode.dot, packet] using band_dot A u v w t c
      by_cases hn : b = -1
      · subst b
        simp [Mode.dot, packet]
        push_cast at *
        have h := band_dot A u v w t (-c)
        push_cast at h
        linarith
      simp [packet, hb, hn, Mode.dot, zeroMode]
    simp [packet, ha, Mode.dot, zeroMode]
  · rintro t _ ⟨a,b,c⟩
    have z := hasDerivAt_const t (0 : ℝ)
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 1
      · subst b
        simpa [packet, rhs, project, weight, Mode.dot] using band_deriv A u v w t c
      by_cases hn : b = -1
      · subst b
        have h := band_deriv A u v w t (-c)
        simpa [packet, rhs, project, weight, Mode.dot, neg_sub,
          show -(c+1) = -c-1 by omega, show 1-c = -c+1 by omega, add_comm] using h
      simpa [packet, hb, hn, rhs, project, Mode.dot, zeroMode] using z
    simpa [packet, ha, rhs, project, Mode.dot, zeroMode] using z

private theorem energy_of_support {q : Flow} {t E : ℝ} (s : Finset Wave)
    (support : ∀ k ∉ s, q.mass t k = 0)
    (bound : ∑ k ∈ s, q.mass t k ≤ 2 * E) : q.energyLE t E := by
  intro r
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := r) (s₂ := s)) (fun k hk hn =>
    support k (fun hs => hn (Finset.mem_inter.mpr ⟨hk, hs⟩)))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_).trans bound
  intros
  unfold Flow.mass Mode.mass
  positivity

private def active : Finset Wave :=
  insert (0,1,-1) (insert (0,-1,1) (insert (0,1,3) (insert (0,-1,-3) inputs)))

private theorem packet_finite (A u v w t : ℝ) : ∃ E, (packet A u v w).energyLE t E := by
  refine ⟨(∑ k ∈ active, (packet A u v w).mass t k) / 2,
    energy_of_support active ?_ (by linarith)⟩
  rintro ⟨a,b,c⟩ hk
  simp [active, inputs] at hk
  have off : (packet A u v w).re t (a,b,c) = zeroMode := by
    simp only [packet, band]
    split_ifs <;> first | rfl | omega
  simp [Flow.mass, off, show (packet A u v w).im t (a,b,c) = zeroMode from rfl, zeroMode, Mode.mass]

private theorem packet_initial (A u v w : ℝ) (cost : u^2 + v^2 + 5*w^2 ≤ 1) :
    (packet A u v w).energyLE 0 1 := by
  apply energy_of_support inputs
  · rintro ⟨a,b,c⟩ hk
    simp [inputs] at hk
    simp [Flow.mass, packet, Mode.mass, band, zeroMode]
    split_ifs <;> first | omega | norm_num
  · rw [sum_inputs]
    norm_num [Flow.mass, packet, Mode.mass, band, zeroMode]
    linarith

theorem packet_admissible (A u v w : ℝ) {T : ℝ} (hT : 0 ≤ T) (cost : u^2 + v^2 + 5*w^2 ≤ 1) :
    Admissible A (packet A u v w) T := by
  refine ⟨hT, packet_real A u v w T, ?_, ?_, ?_, fun t _ => packet_finite A u v w t,
    packet_initial A u v w cost⟩
  · constructor
    · intros
      simp [packet, Mode.dot, zeroMode]
    · rintro t _ ⟨a,b,c⟩
      simpa [packet, rhs, project, Mode.dot, zeroMode] using hasDerivAt_const t (0 : ℝ)
  · rintro t _ ⟨a,b,c⟩
    simp [packet]
    split_ifs <;> first | rfl | omega
  · intros
    simp [packet, zeroMode]

theorem packet_observed (A u v w t : ℝ) :
    let x := Real.exp (-t)
    observed (packet A u v w) t =
      (x^2*u - A/2*(x-x^2)*v - A/6*(x^2-x^5)*w)^2 := by
  simp [observed, packet, band, zeroMode]

end
end Navier.Shear

/-- info: 'Navier.Shear.packet_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.packet_admissible

/-- info: 'Navier.Shear.packet_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.packet_observed
