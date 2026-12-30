import Max.Hypotheses.PolyMax.Meridian.Layers.Expansion

/-! # Finite-center and exterior moment expansions

The same model at the origin governs both expansions. At a finite
center one transforms the charges and the sites. At infinity one
inverts the observation point and extracts its Coulomb kernel.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Layers

open Finset Complex Filter Topology Asymptotics
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {k : ℕ} {x : ℝ}

def model (a q : Fin n → ℝ) (z : ℂ) := ∑ i, (q i : ℂ) * kernel (1 - a i * z)

def invertedSites (a : Fin n → ℝ) (x : ℝ) := fun i => -(x - a i)⁻¹

def invertedCharges (a q : Fin n → ℝ) (x : ℝ) :=
  fun i => q i * ((x - a i) / |x - a i| ^ 3)

theorem forceC_add (q : Fin n → ℝ) (away : ∀ i, x ≠ a i) (z : ℂ) :
    forceC a q (x + z) = model (invertedSites a x) (invertedCharges a q x) z := by
  rw [forceC_eq]
  refine sum_congr rfl fun i _ => ?_
  have ne : ((x - a i : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr (away i))
  have e : (x : ℂ) + z - a i = ↑(x - a i) * (1 - ↑(invertedSites a x i) * z) := by
    unfold invertedSites
    rw [ofReal_neg, ofReal_inv]
    field_simp
    push_cast
    ring
  rw [e, kernel_mul, ← mul_assoc]
  simp only [invertedCharges, kernel, ofReal_mul, ofReal_div, ofReal_pow, norm_real,
    Real.norm_eq_abs]

theorem forceC_exterior (a q : Fin n → ℝ) {z : ℂ} (nz : z ≠ 0) :
    forceC a q z = kernel z * model a q z⁻¹ := by
  rw [forceC_eq, model, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show z - ↑(a i) = z * (1 - (a i : ℂ) * z⁻¹) by field_simp,
    kernel_mul, mul_left_comm]

theorem model_expansion (a q : Fin n → ℝ) (k : ℕ) :
    (fun z => model a q z - ∑ j ∈ range k, ↑(moment a q j) * layer j z) =O[𝓝 0]
      (fun z => z^k) := by
  let R := fun (i : Fin n) (z : ℂ) =>
    (q i : ℂ) * (kernel (1 - a i * z) - ∑ j ∈ range k, layer j (a i * z))
  have bound (i : Fin n) (_ : i ∈ univ) : R i =O[𝓝 0] (fun z => z^k) := by
    have lim : Tendsto (fun z : ℂ => (a i : ℂ)*z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (a i : ℂ))).mul
        (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0))
    have p := ((isBigO_refl (fun z : ℂ => z^k) (𝓝 0)).const_mul_left ((a i : ℂ)^k))
    exact (((kernel_expansion k).comp_tendsto lim).const_mul_left (q i : ℂ)).trans
      (p.congr (fun z => (mul_pow (a i : ℂ) z k).symm) (fun _ => rfl))
  apply (IsBigO.sum bound).congr _ (fun _ => rfl)
  intro z
  simp only [R, mul_sub, sum_sub_distrib, model]
  congr 1
  simp only [moment, ofReal_sum, ofReal_mul, ofReal_pow, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [layer_smul, mul_assoc]

theorem model_leading (lower : ∀ j < k, moment a q j = 0) :
    (fun z => model a q z - ↑(moment a q k) * layer k z) =O[𝓝 0] (fun z => z^(k+1)) := by
  apply (model_expansion a q (k+1)).congr _ (fun _ => rfl)
  intro z
  rw [sum_range_succ, sum_eq_zero fun j hj => by rw [lower j (mem_range.mp hj), ofReal_zero,
    zero_mul], zero_add]

theorem axial_leading (away : ∀ i, x ≠ a i) (lower : ∀ j < k, axialMoment a q x j = 0) :
    (fun z => forceC a q (x+z) - ↑(axialMoment a q x k) * layer k z) =O[𝓝 0]
      (fun z : ℂ => z^(k+1)) := by
  simp_rw [forceC_add q away]
  exact model_leading (a := invertedSites a x) (q := invertedCharges a q x) lower

end
end Max.Hypotheses.PolyMax.Meridian.Layers
