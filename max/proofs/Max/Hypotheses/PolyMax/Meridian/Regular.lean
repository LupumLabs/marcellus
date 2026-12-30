import Max.Hypotheses.PolyMax.Meridian.Coordinates
import Max.Hypotheses.PolyMax.WeightGeneric

/-! # Generic meridian equations

Two distinct charges control the axial component and the inverse-cube
weight sum independently, including at points on the axis.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open MeasureTheory Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {x : ℝ × ℝ}

def Regular (a q : Fin n → ℝ) : Prop :=
  ∀ x, (∀ i, plane x ≠ axis (a i)) → system a q x = 0 →
    Function.Surjective (fderiv ℝ (system a q) x)

private def parameter (a : Fin n → ℝ) (x : ℝ × ℝ) : (Fin n → ℝ) →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => system a t x
    map_add' := by
      intro t u
      ext <;> simp [system, force_first, total, weight, add_div, add_mul, sum_add_distrib]
    map_smul' := by
      intro c t
      ext <;> simp [system, force_first, total, weight, mul_sum, mul_div_assoc, mul_assoc]
  }

private theorem one_charge (away : ∀ i, plane x ≠ axis (a i)) (i : Fin n) (s : ℝ) :
    parameter a x (Pi.single i (s * dist (plane x) (axis (a i)) ^ 3)) =
      (s * (x.1 - a i), s) := by
  change system _ _ _ = _
  have ne := pow_ne_zero 3 (dist_ne_zero.mpr (away i))
  ext <;> simp [system, total, force_first, weight, Pi.single_apply, ite_div, ite_mul, ne]

private theorem rank [Nontrivial (Fin n)] (ha : Function.Injective a)
    (away : ∀ i, plane x ≠ axis (a i)) : Function.Surjective (parameter a x) := by
  obtain ⟨i,j,ij⟩ := exists_pair_ne (Fin n)
  rintro ⟨u,v⟩
  let s := (u - v * (x.1 - a j)) / (a j - a i)
  refine ⟨Pi.single i (s * dist (plane x) (axis (a i)) ^ 3) +
    Pi.single j ((v-s) * dist (plane x) (axis (a j)) ^ 3), ?_⟩
  rw [map_add, one_charge away, one_charge away]
  have e := div_mul_cancel₀ (u - v * (x.1 - a j)) (sub_ne_zero.mpr (ha.ne ij.symm))
  change s * (a j - a i) = _ at e
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> linarith

theorem ae_regular [Nontrivial (Fin n)] (ha : Function.Injective a) :
    ∀ᵐ q : Fin n → ℝ, Regular a q := by
  let U := {z : (Fin n → ℝ) × ℝ × ℝ | ∀ i, plane z.2 ≠ axis (a i)}
  let F := fun z : (Fin n → ℝ) × ℝ × ℝ => system a z.1 z.2
  have h : ∀ᵐ q ∂volume, ∀ x, (q,x) ∈ U → system a q x = 0 →
      Function.Bijective (fderiv ℝ (system a q) x) := by
    apply Parametric.ae_regular (F := F) (U := U) volume (fun _ h => system_smooth h)
    intro z hz _
    change Function.Surjective (fderiv ℝ (parameter a z.2) z.1)
    rw [(parameter a z.2).hasFDerivAt.fderiv]
    exact rank ha hz
  exact h.mono fun _ good x off hz => (good x off hz).2

theorem frequently_regular [NeZero n] [Nontrivial (Fin n)] (ha : Function.Injective a)
    (q : Fin n → ℝ) :
    ∃ᶠ t in 𝓝 q, ((∀ i, t i ≠ 0) ∧ ∑ i, t i ≠ 0) ∧ Regular a t :=
  mem_closure_iff_frequently.mp
    (Measure.dense_of_ae (ae_nonzero_weights.and (ae_regular ha)) q)

end
end Max.Hypotheses.PolyMax.Meridian
