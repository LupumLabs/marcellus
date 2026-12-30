import Max.Hypotheses.PolyMax.Realization.Bounds
import Max.Hypotheses.PolyMax.Realization.Unit

/-! # Integer certificates with charge unit one

The checker certifies the selected roots. Geometry, neutrality and
regularity of the entire locus are proved separately for the same input.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {D N m : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {U V : Set Space} {b : ℝ}

structure UnitCertificate (C : Certificate N m) (b : ℝ) : Prop where
  valid : C.Valid
  square : ∀ i, C.charges i ^ 2 = 1
  neutral : ∑ i, C.charges i = 0
  cap : ∃ a : ℕ, 0 < a ∧ ∀ i, ‖latticeSite (C.sites i)‖ = (a : ℝ) ∧
    a * b < (latticeSite (C.sites i)) 1 ∧ (C.sites i 0 = 0 ∨ C.sites i 2 = 0)
  dipole : (∑ i, (C.charges i : ℝ) • latticeSite (C.sites i)) ≠ 0
  finite : {x | Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x}.Finite
  regular : ∀ x, Equilibrium (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x →
    Nondegenerate (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) x

theorem UnitPair.certificate [NeZero N] (pair : UnitPair p q D U V) (cap : ∀ i, b < p i 1) :
    ∃ C : Certificate N (unitCount D), IntegerModel C p q ∧ UnitCertificate C b := by
  have nz (i) : q i ≠ 0 := by
    intro h
    simpa [h] using pair.square i
  have integer (i) : ∃ z : ℤ, (z : ℝ) = q i := by
    rcases sq_eq_one_iff.mp (pair.square i) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose c hc using integer
  obtain ⟨C, model, eq⟩ := integer_of_count_fixed pair.inj nz pair.rational (funext hc)
    pair.finite pair.regular pair.count
  have qeq (i) : (C.charges i : ℝ) = q i := by rw [eq, hc]
  obtain ⟨a, _, ha, _, sites, _⟩ := model.scales
  have pos : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have site (i) : latticeSite (C.sites i) = (a : ℝ) • p i := congrFun sites i
  refine ⟨C, model, model.valid, ?_, ?_, ⟨a, ha, ?_⟩, ?_, model.finite pair.finite,
    model.regular pair.regular⟩
  · intro i
    exact_mod_cast (show (C.charges i : ℝ)^2 = 1 by rw [qeq, pair.square])
  · exact_mod_cast (show ∑ i, (C.charges i : ℝ) = 0 by simp only [qeq, pair.neutral])
  · intro i
    rw [site, norm_smul, Real.norm_of_nonneg pos.le, pair.unit, mul_one]
    refine ⟨rfl, mul_lt_mul_of_pos_left (cap i) pos, ?_⟩
    have zero (k : Fin 3) (h : p i k = 0) : C.sites i k = 0 := by
      have hz : latticeSite (C.sites i) k = 0 := by
        rw [site, PiLp.smul_apply, h, smul_zero]
      exact_mod_cast (show (C.sites i k : ℝ) = 0 from hz)
    exact (pair.flat i).imp (zero 0) (zero 2)
  · simp only [qeq, site, smul_comm _ (a : ℝ), ← Finset.smul_sum]
    exact smul_ne_zero pos.ne' pair.dipole

theorem unit_certificate (hd : 3 ≤ D) (ev : Even N) (size : 4*D+4 ≤ N) (hb : b < 1) :
    ∃ C : Certificate N (unitCount D), UnitCertificate C b := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨_, all⟩ := unit_concentrated hd ev size
  obtain ⟨_, tall, pair⟩ := all b hb 1 zero_lt_one
  obtain ⟨C, _, cert⟩ := pair.certificate tall
  exact ⟨C, cert⟩

/-- On the subsequence N = 8k+8 the index correction gives a positive
linear term in addition to the cubic in N−8. -/
theorem unit_identity {k : ℕ} (hk : 0 < k) :
    96 * unitCount (2*k+1) = (8*k)^3 + 32*(8*k) := by
  have h := cluster_identity (2*k-1)
  rw [show 2*k-1+2 = 2*k+1 by omega, show 4*(2*k-1+1) = 8*k by omega] at h
  simp only [unitCount, HarmonicJet.δ, if_pos (show Odd (2*k+1) from ⟨k,rfl⟩)]
  omega

/-- No fixed quadratic coefficient suffices, even inside any one cap
with integer sites and unit charge magnitudes. -/
theorem unit_superquadratic (A : ℕ) (hb : b < 1) :
    ∃ N m : ℕ, ∃ C : Certificate N m, UnitCertificate C b ∧ A*N^2 < m := by
  let k := 48*A+1
  have hk : 0 < k := by unfold k; omega
  have ev : Even (8*k+8) := ⟨4*k+4, by omega⟩
  obtain ⟨C, cert⟩ := unit_certificate (show 3 ≤ 2*k+1 by omega) ev (by omega) hb
  refine ⟨_, _, C, cert, ?_⟩
  have h : 96 * (A*(8*k+8)^2) < (8*k)^3 := calc
    _ ≤ 96 * (A*(2*(8*k))^2) := by gcongr; omega
    _ = 384*A * (8*k)^2 := by ring
    _ < (8*k) * (8*k)^2 := Nat.mul_lt_mul_of_pos_right (by unfold k; omega) (by positivity)
    _ = _ := by ring
  have := unit_identity hk
  omega

end
end Max.Hypotheses.PolyMax.Realization
