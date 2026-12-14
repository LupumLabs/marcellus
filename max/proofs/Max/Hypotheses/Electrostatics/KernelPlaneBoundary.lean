import Max.Hypotheses.Electrostatics.KernelBoundarySlope
import Max.Hypotheses.Electrostatics.KernelPlaneShift
import Max.Hypotheses.Electrostatics.KernelLatitudeLayers

/-! # Adjacent harmonic layers at a double zero

For F = (a − b) p² and a linear harmonic a, the commutator of the spherical
Laplacian with multiplication by a vanishes at each zero of p.
The radial derivative of (a − b)F there is nonpositive.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset Real MeasureTheory SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace Plane
open Rotation

variable {a p : V → ℝ} {j D : ℕ} {g u d : Fin (D+1) → V → ℝ}
  (dim : finrank ℝ V = 3) (ha : HarmonicLayer 1 a)
  (hg : ∀ i, HarmonicLayer i.val (g i)) (hu : ∀ i, HarmonicLayer (i.val+1) (u i))
  (hd : ∀ i, HarmonicLayer (i.val-1) (d i)) (hz : ∀ i, i.val = 0 → d i = 0)
  (split : ∀ i z, ‖z‖ = 1 → u i z + d i z = a z * g i z)
  {b : ℝ} (total : ∑ i, g i = (a - fun _ => b) * (p*p))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include split total in
theorem square (z : V) (h : ‖z‖ = 1) :
    (∑ i, u i z) + (∑ i, d i z) - b * ∑ i, g i z = ((a z - b) * p z)^2 := by
  rw [← sum_add_distrib]
  simp only [split _ z h, ← mul_sum, ← Finset.sum_apply, total, Pi.mul_apply, Pi.sub_apply]
  ring

include dim hg hu hd hz split total in
theorem slope (z : UnitNode V) (zero : p z.val = 0) :
    (∑ i, (((i.val:ℝ)+1) * u i z.val + (i.val-1:ℝ) * d i z.val)) -
      b * ∑ i, i.val * g i z.val ≤ 0 := by
  let n : (Fin (D+1) ⊕ Fin (D+1)) ⊕ Fin (D+1) → ℕ :=
    Sum.elim (Sum.elim (fun i => i.val+1) (fun i => i.val-1)) Fin.val
  let G := Sum.elim (Sum.elim u d) (fun i => (-b) • g i)
  have hg' (i) : HarmonicLayer (n i) (G i) := by
    rcases i with (i|i)|i
    · exact hu i
    · exact hd i
    · change HarmonicLayer i.val ((-b) • g i)
      have hi := hg i
      cases e : i.val with
      | zero =>
        rw [e] at hi
        exact Submodule.smul_mem _ _ (show g i ∈ space V 0 from hi)
      | succ k =>
        rw [e] at hi
        have hi' : Band.Layer k (g i) := hi
        refine ⟨Submodule.smul_mem _ _ hi'.1, fun f hf => ?_⟩
        change Band.pairing ((-b) • restrict hi'.1) (restrict hf) = 0
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        change -b * Band.pair (g i) f = 0
        rw [hi'.2 f hf, mul_zero]
  have le (i) : n i ≤ D+1 := by
    rcases i with (i|i)|i <;> simp only [n, Sum.elim_inl, Sum.elim_inr] <;> omega
  have eq (x : V) (h : ‖x‖ = 1) : ∑ i, G i x = ((a x - b) * p x)^2 := by
    simp only [G, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      ← mul_sum]
    rw [neg_mul, ← sub_eq_add_neg]
    exact square split total x h
  have bound := boundary_slope dim hg' le (fun x h => by rw [eq _ h]; positivity) z
    (by rw [eq _ z.property, zero]; ring)
  simp only [Fintype.sum_sum_type, n, G, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_left_comm (↑_ : ℝ) (-b), ← mul_sum] at bound
  rw [neg_mul, ← sub_eq_add_neg] at bound
  rw [← sum_add_distrib] at bound
  refine le_trans (le_of_eq (congrArg (· - _) (sum_congr rfl fun i _ => ?_))) bound
  rw [Nat.cast_succ]
  by_cases h : i.val = 0
  · simp [hz i h]
  rw [Nat.cast_sub (by omega), Nat.cast_one]

include dim ha in
private theorem lap_difference {b : V → ℝ} (hb : b ∈ space V j) (z : UnitNode V)
    (bz : b z.val = 0) (db : ∀ k, X dim k b z.val = 0) :
    laplacian dim (a*b) z.val = a z.val * laplacian dim b z.val := by
  rw [laplacian_apply, laplacian_apply, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Rotation.mul dim k ha.mem hb, map_add,
    Rotation.mul dim k (Rotation.mem dim k ha.mem) hb,
    Rotation.mul dim k ha.mem (Rotation.mem dim k hb)]
  simp only [Pi.add_apply, Pi.mul_apply, bz, db, mul_zero, zero_add]

include dim ha hg hu hd hz split in
private theorem shift (i : Fin (D+1)) (z : UnitNode V) :
    laplacian dim (a*g i) z.val - a z.val * laplacian dim (g i) z.val =
      -2 * (((i.val:ℝ)+1)*u i z.val - i.val*d i z.val) := by
  have eq : laplacian dim (a*g i) z.val = laplacian dim (u i + d i) z.val := by
    have h₁ := mul_mem ha.mem (hg i).mem
    have h₂ := Submodule.add_mem _ (hu i).mem (mono (by omega) (hd i).mem)
    rw [laplacian_apply, laplacian_apply]
    exact sum_congr rfl fun k _ => congr_sphere dim k (Rotation.mem dim k h₁)
      (Rotation.mem dim k h₂) (congr_sphere dim k h₁ h₂ (fun x hx => (split i x hx).symm))
      z.val z.property
  rw [eq, map_add, Pi.add_apply, laplacian_apply, laplacian_apply, laplacian_apply,
    eigen dim (hu i) _ z.property, eigen dim (hd i) _ z.property, eigen dim (hg i) _ z.property]
  have h := split i _ z.property
  by_cases hn : i.val = 0
  · simp only [hn, hz i hn, Pi.zero_apply, Nat.cast_zero, mul_zero, sub_zero,
      add_zero, Nat.cast_succ]
    ring
  rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_succ]
  linear_combination -(i.val:ℝ)*(i.val+1)*h

include dim ha hg hu hd hz split total in
theorem commutator (hp : p ∈ space V j) (z : UnitNode V) (zero : p z.val = 0) :
    ∑ i, (((i.val:ℝ)+1)*u i z.val - i.val*d i z.val) = 0 := by
  have h := sum_congr (s₁ := univ) rfl fun i _ => shift dim ha hg hu hd hz split i z
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Finset.sum_apply, ← Finset.sum_apply,
    ← map_sum, ← map_sum, ← Finset.mul_sum, total] at h
  have hb : (a - fun _ => b) ∈ space V 1 := Submodule.sub_mem _ ha.mem (const_mem b)
  have eq := lap_difference dim ha (mul_mem hb (mul_mem hp hp)) z
    (by simp [zero]) (fun k => by
      rw [Rotation.mul dim k hb (mul_mem hp hp), Rotation.mul dim k hp hp]
      simp [zero])
  linarith only [h, eq]

end Plane
end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
