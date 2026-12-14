import Max.Hypotheses.Electrostatics.FourCapsProfile
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Tactic.LinearCombination

/-! # Three inverse pairs and the center

Each scalar source vector in the open unit ball determines one interior
site and its unit-sphere inverse. The interior charge has the sign of
the scalar coefficient, and inversion changes the sign. The origin carries
the independently specified charge `h`.
-/

namespace Max.Hypotheses.Electrostatics.ProfilePairs

open EuclideanGeometry FourCaps
set_option autoImplicit false
noncomputable section

abbrev Site := Option (Fin 3 × Bool)

def gap (v : Point) : ℝ := Real.sqrt (1 - ‖v‖ ^ 2)

def inside (v : Point) : Point := (1 + gap v)⁻¹ • v

def outside (v : Point) : Point := inversion 0 1 (inside v)

def strength (v : Point) (a : ℝ) : ℝ :=
  a * Real.sqrt 2 / (gap v * Real.sqrt (1 + gap v))

def sites (b : Fin 3 → Point) : Site → Point
  | none => 0
  | some (i, false) => inside (b i)
  | some (i, true) => outside (b i)

def charges (b : Fin 3 → Point) (A : Fin 3 → ℝ) (h : ℝ) : Site → ℝ
  | none => h
  | some (i, false) => strength (b i) (A i)
  | some (i, true) => -strength (b i) (A i) / ‖inside (b i)‖

variable {b : Fin 3 → Point} {A : Fin 3 → ℝ} {h : ℝ} {v x : Point}

theorem card : Fintype.card Site = 7 := by simp [Site]

theorem gap_pos (hu : ‖v‖ < 1) : 0 < gap v :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v])

theorem gap_add_pos (v : Point) : 0 < 1 + gap v :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

theorem inside_ne_zero (hv : v ≠ 0) : inside v ≠ 0 :=
  smul_ne_zero (inv_ne_zero (gap_add_pos v).ne') hv

theorem inside_lt (hu : ‖v‖ < 1) : ‖inside v‖ < 1 := by
  rw [inside, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (gap_add_pos v)),
    inv_mul_lt_iff₀ (gap_add_pos v)]
  linarith [gap_pos hu]

theorem inside_sq (hu : ‖v‖ < 1) :
    ‖inside v‖ ^ 2 = (1 - gap v) / (1 + gap v) := by
  have hg : gap v ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg v])
  rw [inside, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [(gap_add_pos v).ne']
  nlinarith

theorem recover (hu : ‖v‖ < 1) : (2 / (1 + ‖inside v‖ ^ 2)) • inside v = v := by
  rw [inside_sq hu, inside, smul_smul]
  have e : (2 / (1 + (1 - gap v) / (1 + gap v))) * (1 + gap v)⁻¹ = 1 := by
    rw [← div_eq_mul_inv, div_div, add_mul, div_mul_cancel₀ _ (gap_add_pos v).ne']
    ring_nf
  rw [e, one_smul]

theorem outside_eq (v : Point) : outside v = (‖inside v‖ ^ 2)⁻¹ • inside v := by
  simp [outside, inversion_def]

theorem outside_norm (v : Point) : ‖outside v‖ = ‖inside v‖⁻¹ := by
  simpa [outside] using dist_inversion_center (0 : Point) (inside v) 1

theorem outside_gt (hv : v ≠ 0) (hu : ‖v‖ < 1) : 1 < ‖outside v‖ := by
  rw [outside_norm, one_lt_inv₀ (norm_pos_iff.mpr (inside_ne_zero hv))]
  exact inside_lt hu

theorem inside_independent (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (fun i => inside (b i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  simp only [inside, smul_smul] at hg
  have e := Fintype.linearIndependent_iff.mp hb (fun j => g j * (1 + gap (b j))⁻¹) hg i
  exact (mul_eq_zero.mp e).resolve_right (inv_ne_zero (gap_add_pos _).ne')

theorem spanning (hb : LinearIndependent ℝ b) : affineSpan ℝ (Set.range (sites b)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Point Point]
  have hs := (inside_independent hb).span_eq_top_of_card_eq_finrank (by simp [Point])
  apply top_unique
  rw [← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simpa [sites] using vsub_mem_vectorSpan ℝ
    (Set.mem_range_self (f := sites b) (some (i, false))) (Set.mem_range_self (f := sites b) none)

theorem sites_injective (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1) :
    Function.Injective (sites b) := by
  have hi := (inside_independent hb).injective
  have ho := (inversion_injective (0 : Point) one_ne_zero).comp hi
  have hn (i) := inside_ne_zero (hb.ne_zero i)
  have hm (i) : outside (b i) ≠ 0 := (inversion_eq_center one_ne_zero).not.mpr (hn i)
  have sep (i j) : inside (b i) ≠ outside (b j) :=
    fun e => (lt_trans (inside_lt (hu i)) (outside_gt (hb.ne_zero j) (hu j))).ne
      (congrArg norm e)
  rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) e
  · rfl
  · exact (hn _ e.symm).elim
  · exact (hm _ e.symm).elim
  · exact (hn _ e).elim
  · rw [hi e]
  · exact (sep _ _ e).elim
  · exact (hm _ e).elim
  · exact (sep _ _ e.symm).elim
  · rw [ho e]

theorem strength_pos_iff (hu : ‖v‖ < 1) (a : ℝ) : 0 < strength v a ↔ 0 < a := by
  rw [strength, div_pos_iff_of_pos_right
    (mul_pos (gap_pos hu) (Real.sqrt_pos.mpr (gap_add_pos v))),
    mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr zero_lt_two)]

theorem strength_ne_zero {a : ℝ} (hu : ‖v‖ < 1) (ha : a ≠ 0) : strength v a ≠ 0 :=
  div_ne_zero (mul_ne_zero ha (by positivity)) (mul_ne_zero (gap_pos hu).ne'
    (Real.sqrt_pos.mpr (gap_add_pos v)).ne')

theorem charges_ne_zero (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hA : ∀ i, A i ≠ 0) (hh : h ≠ 0) : ∀ i, charges b A h i ≠ 0 := by
  rintro (_ | ⟨i, _ | _⟩)
  · exact hh
  · exact strength_ne_zero (hu i) (hA i)
  · exact div_ne_zero (neg_ne_zero.mpr (strength_ne_zero (hu i) (hA i)))
      (norm_ne_zero_iff.mpr (inside_ne_zero (hb.ne_zero i)))

theorem away (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1) (hx : ‖x‖ = 1) :
    ∀ i, x ≠ sites b i := by
  rintro (_ | ⟨i, _ | _⟩) e
  · simp [e, sites] at hx
  · exact (inside_lt (hu i)).ne ((congrArg norm e.symm).trans hx)
  · exact (outside_gt (hb.ne_zero i) (hu i)).ne (hx.symm.trans (congrArg norm e))

end
end Max.Hypotheses.Electrostatics.ProfilePairs
