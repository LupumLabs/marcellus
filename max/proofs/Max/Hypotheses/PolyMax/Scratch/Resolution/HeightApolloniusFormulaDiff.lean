import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormula

/-! # Clearing first derivatives on the positive sheet

Multiplication by the product of all reference distances suffices
for every first derivative. No lower bound for these distances or for
the separation of the reference sites is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaDiff

open HeightApolloniusFormula Finset Filter Topology
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {b d : ℕ} {r : Fin b → Space} {f : Space → ℝ} {x : Space}

def clear (r : Fin b → Space) (x : Space) := ∏ i, dist x (r i)

def unit (k : Fin 3) : Space := EuclideanSpace.single k 1

theorem smooth (h : Built r d f) (off : Off r x) : ContDiffAt ℝ ω f x := by
  induction h with
  | const _ => exact contDiffAt_const
  | coord i => exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
  | radius i =>
    simp only [dist_eq_norm]
    exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr (off i))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ _ a => exact a

theorem diff (h : Built r d f) (off : Off r x) : DifferentiableAt ℝ f x :=
  (smooth h off).differentiableAt (by simp)

theorem near (off : Off r x) : ∀ᶠ y in 𝓝 x, Off r y :=
  eventually_all.mpr fun i => continuousAt_id.eventually_ne (off i)

theorem positive (off : Off r x) : 0 < clear r x :=
  prod_pos fun i _ => dist_pos.mpr (off i)

theorem denominator (r : Fin b → Space) : Built r b (clear r) := by
  have h := HeightApolloniusFormula.prod univ (F := fun i y => dist y (r i))
    (fun i _ => Built.radius i)
  rwa [card_univ,Fintype.card_fin,mul_one] at h

theorem radial {a : Space} (off : x ≠ a) (k : Fin 3) :
    dist x a * fderiv ℝ (fun y => dist y a) x (unit k) = (x-a) k := by
  have sq := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr off)
  have h := sq.sqrt (pow_ne_zero 2 pos.ne')
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at h
  simp only [dist_eq_norm,h.fderiv,two_smul,_root_.smul_apply,_root_.add_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,innerSL_apply_apply,unit,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial]
  field_simp
  ring

theorem single (r : Fin b → Space) (i : Fin b) (k : Fin 3) :
    ∃ g, Built r (b+1) g ∧ ∀ x, Off r x →
      g x = clear r x * fderiv ℝ (fun y => dist y (r i)) x (unit k) := by
  let T := univ.erase i
  have h := HeightApolloniusFormula.prod T (F := fun j y => dist y (r j))
    (fun j _ => Built.radius j)
  have len : T.card ≤ b := by simpa using T.card_le_univ
  refine ⟨_,(h.mul (translated (r i) k)).raise (by omega),?_⟩
  intro y off
  rw [clear,← prod_erase_mul _ _ (mem_univ i),mul_assoc,radial (off i)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaDiff
