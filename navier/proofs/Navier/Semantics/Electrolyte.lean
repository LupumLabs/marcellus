import Navier.Semantics.HybridModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary electrolyte on the periodic ring

A dilute ideal binary salt: two ions, constant diffusivities `Dp, Dm > 0`, valences
`zp > 0 > zm`, ion concentrations `νp c` and `νm c` with `zp νp + zm νm = 0`. Units: `F = 1`,
`RT/F = 1`; the face current `I` is the charge flux divided by `F`.

* The centred closure solves the face-current condition for the potential jump. Then each ion
  carries `ν±` times the linear salt flux `−D_s Δc/h` plus the constant offset `t± I/z±`, for
  every nonzero face mean (`cation_split`, `anion_split`).
* A constant offset has zero divergence. Thus each ion evolves by `ν±` times the periodic
  generator of `HybridModel` with rates `D_s/h² + max(±u, 0)/h`, for every current
  (`cation_rate`, `anion_rate`), and the species fields evolve by the same exact flow
  (`species_flow_scaling`).
* With logarithmic face means, the zero-current diffusion jumps telescope to zero around the
  ring (`log_mean_loop`).
* The Bernoulli function and the Scharfetter–Gummel flux: `B(−s) = e^s B(s)`, `B > 0`, the
  centred flux at zero jump, and zero flux on the Boltzmann ratio.

All results use exact real arithmetic. They do not refer to binary64 evaluation or to the
Rust readouts in `navier::electrolyte`.
-/

namespace Navier.Semantics.Electrolyte

open scoped NNReal

/-- Dilute ideal binary salt. `c₊ = νp c`, `c₋ = νm c`, and `zp νp + zm νm = 0`. -/
structure Binary where
  zp : ℝ
  zm : ℝ
  νp : ℝ
  νm : ℝ
  Dp : ℝ
  Dm : ℝ
  zp_pos : 0 < zp
  zm_neg : zm < 0
  νp_pos : 0 < νp
  neutral : zp * νp + zm * νm = 0
  Dp_pos : 0 < Dp
  Dm_pos : 0 < Dm

namespace Binary

variable (s : Binary)

/-- `Γ = zp Dp − zm Dm`. -/
noncomputable def gap : ℝ := s.zp * s.Dp - s.zm * s.Dm

/-- The salt diffusivity `D_s = Dp Dm (zp − zm)/Γ`. -/
noncomputable def salt : ℝ := s.Dp * s.Dm * (s.zp - s.zm) / s.gap

/-- The cation transference number `t₊ = zp Dp/Γ`. -/
noncomputable def tp : ℝ := s.zp * s.Dp / s.gap

/-- The anion transference number `t₋ = −zm Dm/Γ`. -/
noncomputable def tm : ℝ := -(s.zm * s.Dm) / s.gap

theorem gap_pos : 0 < s.gap := by
  unfold gap; nlinarith [s.zp_pos, s.zm_neg, s.Dp_pos, s.Dm_pos]

theorem salt_pos : 0 < s.salt :=
  div_pos (mul_pos (mul_pos s.Dp_pos s.Dm_pos) (by linarith [s.zp_pos, s.zm_neg])) s.gap_pos

/-- Face closure: the potential jump that carries current `I` through face mean `m`. -/
noncomputable def jump (h m dc I : ℝ) : ℝ :=
  -(I * h + s.zp * s.νp * (s.Dp - s.Dm) * dc) / (s.zp * s.νp * s.gap * m)

/-- Centred Nernst–Planck face fluxes of the two ions for the salt difference `dc`. -/
noncomputable def cation (h m dc I : ℝ) : ℝ :=
  -s.Dp * (s.νp * dc + s.zp * (s.νp * m) * s.jump h m dc I) / h

noncomputable def anion (h m dc I : ℝ) : ℝ :=
  -s.Dm * (s.νm * dc + s.zm * (s.νm * m) * s.jump h m dc I) / h

/-- The closure carries exactly the face current, for every face mean. -/
theorem face_current {h m : ℝ} (hh : h ≠ 0) (hm : m ≠ 0) (dc I : ℝ) :
    s.zp * s.cation h m dc I + s.zm * s.anion h m dc I = I := by
  have hg : s.gap ≠ 0 := s.gap_pos.ne'
  have hz := s.zp_pos.ne'
  have hzm := s.zm_neg.ne
  have hν := s.νp_pos.ne'
  have hνm : s.νm = -(s.zp * s.νp) / s.zm := by
    field_simp; linarith [s.neutral]
  unfold cation anion jump
  rw [hνm]
  field_simp
  unfold gap
  ring

/-- The cation flux is `νp` times the linear salt flux plus a face-independent offset.
The face mean cancels. -/
theorem cation_split {h m : ℝ} (hh : h ≠ 0) (hm : m ≠ 0) (dc I : ℝ) :
    s.cation h m dc I = s.νp * (-s.salt * dc / h) + s.tp * I / s.zp := by
  have hg : s.gap ≠ 0 := s.gap_pos.ne'
  have hz := s.zp_pos.ne'
  have hν := s.νp_pos.ne'
  unfold cation jump salt tp
  field_simp
  unfold gap
  ring

theorem anion_split {h m : ℝ} (hh : h ≠ 0) (hm : m ≠ 0) (dc I : ℝ) :
    s.anion h m dc I = s.νm * (-s.salt * dc / h) + s.tm * I / s.zm := by
  have hg : s.gap ≠ 0 := s.gap_pos.ne'
  have hz := s.zp_pos.ne'
  have hzm := s.zm_neg.ne
  have hν := s.νp_pos.ne'
  have hνm : s.νm = -(s.zp * s.νp) / s.zm := by
    field_simp; linarith [s.neutral]
  unfold anion jump salt tm
  rw [hνm]
  field_simp
  unfold gap
  ring

/-- 1:1 salt: the salt diffusivity is the ambipolar diffusivity. -/
theorem ambipolar (h1 : s.zp = 1) (h2 : s.zm = -1) :
    s.salt = 2 * s.Dp * s.Dm / (s.Dp + s.Dm) := by
  simp only [salt, gap, h1, h2]; ring_nf

/-- Zero current, 1:1 salt: each ion carries the ambipolar face flux. -/
theorem ambipolar_face (h1 : s.zp = 1) (h2 : s.zm = -1) (hν : s.νp = 1)
    {h m : ℝ} (hh : h ≠ 0) (hm : m ≠ 0) (dc : ℝ) :
    s.cation h m dc 0 = -(2 * s.Dp * s.Dm / (s.Dp + s.Dm)) * dc / h := by
  rw [s.cation_split hh hm, s.ambipolar h1 h2, hν]
  simp

/-- Ring coefficients of the salt: rates `D_s/h² + max(±u, 0)/h`, packet velocity `u`. -/
noncomputable def coefficients {h : ℝ} (hh : 0 < h) (u : ℝ) : HybridModel.Coefficients where
  right := ⟨s.salt / h ^ 2 + max u 0 / h,
    add_nonneg (div_nonneg s.salt_pos.le (sq_nonneg h)) (div_nonneg (le_max_right u 0) hh.le)⟩
  left := ⟨s.salt / h ^ 2 + max (-u) 0 / h,
    add_nonneg (div_nonneg s.salt_pos.le (sq_nonneg h)) (div_nonneg (le_max_right (-u) 0) hh.le)⟩
  velocity := u

/-- Cation flux on face `j → j + 1`: the centred closure plus the shared upwind term. -/
noncomputable def cationFace {N : ℕ} (h u I : ℝ) (m c : Fin N → ℝ) (j : Fin N) : ℝ :=
  s.cation h (m j) (c (finRotate N j) - c j) I +
    s.νp * (max u 0 * c j - max (-u) 0 * c (finRotate N j))

/-- Anion flux on face `j → j + 1`. -/
noncomputable def anionFace {N : ℕ} (h u I : ℝ) (m c : Fin N → ℝ) (j : Fin N) : ℝ :=
  s.anion h (m j) (c (finRotate N j) - c j) I +
    s.νm * (max u 0 * c j - max (-u) 0 * c (finRotate N j))

/-- The resolved cation rate is `νp` times the salt generator, for every current `I` and every
nonzero face mean. -/
theorem cation_rate {N : ℕ} {h : ℝ} (hh : 0 < h) (u I : ℝ) (m c : Fin N → ℝ)
    (hm : ∀ j, m j ≠ 0) (i : Fin N) :
    -(s.cationFace h u I m c i - s.cationFace h u I m c ((finRotate N).symm i)) / h =
      s.νp * HybridModel.generator N (s.coefficients hh u) c i := by
  unfold cationFace
  rw [s.cation_split hh.ne' (hm i), s.cation_split hh.ne' (hm _), HybridModel.generator_apply,
    Equiv.apply_symm_apply]
  have right : ((s.coefficients hh u).right : ℝ) = s.salt / h ^ 2 + max u 0 / h := rfl
  have left : ((s.coefficients hh u).left : ℝ) = s.salt / h ^ 2 + max (-u) 0 / h := rfl
  rw [right, left]
  field_simp
  ring

/-- The resolved anion rate is `νm` times the same salt generator. -/
theorem anion_rate {N : ℕ} {h : ℝ} (hh : 0 < h) (u I : ℝ) (m c : Fin N → ℝ)
    (hm : ∀ j, m j ≠ 0) (i : Fin N) :
    -(s.anionFace h u I m c i - s.anionFace h u I m c ((finRotate N).symm i)) / h =
      s.νm * HybridModel.generator N (s.coefficients hh u) c i := by
  unfold anionFace
  rw [s.anion_split hh.ne' (hm i), s.anion_split hh.ne' (hm _), HybridModel.generator_apply,
    Equiv.apply_symm_apply]
  have right : ((s.coefficients hh u).right : ℝ) = s.salt / h ^ 2 + max u 0 / h := rfl
  have left : ((s.coefficients hh u).left : ℝ) = s.salt / h ^ 2 + max (-u) 0 / h := rfl
  rw [right, left]
  field_simp
  ring

/-- The species fields `ν± • q` evolve by the salt flow, and the evolved charge density is zero in
every cell. -/
theorem species_flow_scaling {N : ℕ} (c : HybridModel.Coefficients) (τ : ℝ≥0) (q : Fin N → ℝ) :
    HybridModel.flow N c τ (s.νp • q) = s.νp • HybridModel.flow N c τ q ∧
      HybridModel.flow N c τ (s.νm • q) = s.νm • HybridModel.flow N c τ q ∧
      ∀ i, s.zp * HybridModel.flow N c τ (s.νp • q) i +
        s.zm * HybridModel.flow N c τ (s.νm • q) i = 0 := by
  refine ⟨map_smul _ _ _, map_smul _ _ _, fun i => ?_⟩
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination HybridModel.flow N c τ q i * s.neutral

end Binary

/-- Cell charge is constant when every face carries the same current `I`. -/
theorem charge_rate {N : ℕ} (Jp Jm : Fin N → ℝ) (zp zm I : ℝ)
    (face : ∀ j, zp * Jp j + zm * Jm j = I) (j : Fin N) :
    zp * (Jp ((finRotate N).symm j) - Jp j) + zm * (Jm ((finRotate N).symm j) - Jm j) = 0 := by
  have a := face ((finRotate N).symm j)
  have b := face j
  linear_combination a - b

/-- Log-mean faces: the zero-current diffusion jumps telescope to zero around the ring. -/
theorem log_mean_loop {N : ℕ} (c : Fin N → ℝ) :
    ∑ j, (Real.log (c (finRotate N j)) - Real.log (c j)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate N) (fun j => Real.log (c j))]
  exact sub_self _

/-! ## Bernoulli function and Scharfetter–Gummel flux -/

/-- Bernoulli function `B s = s / (exp s − 1)`, with `B 0 = 1`. -/
noncomputable def bern (s : ℝ) : ℝ := if s = 0 then 1 else s / (Real.exp s - 1)

theorem bern_neg (s : ℝ) : bern (-s) = Real.exp s * bern s := by
  by_cases hs : s = 0
  · simp [bern, hs]
  have h1 : Real.exp s - 1 ≠ 0 := by
    intro h; apply hs; exact Real.exp_eq_one_iff s |>.mp (by linarith)
  have h2 : Real.exp (-s) - 1 ≠ 0 := by
    intro h; apply hs; have := Real.exp_eq_one_iff (-s) |>.mp (by linarith); linarith
  simp only [bern, hs, neg_eq_zero, if_false]
  rw [Real.exp_neg] at h2 ⊢
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have h3 : 1 - Real.exp s ≠ 0 := fun h => h1 (by linarith)
  field_simp
  ring

theorem bern_pos (s : ℝ) : 0 < bern s := by
  unfold bern
  split_ifs with hs
  · exact one_pos
  rcases lt_or_gt_of_ne hs with h | h
  · have : Real.exp s < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h
    exact div_pos_of_neg_of_neg h (by linarith)
  · have : 1 < Real.exp s := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h
    exact div_pos h (by linarith)

/-- Scharfetter–Gummel face flux from cell `K` to cell `L`. -/
noncomputable def sg (D h s cK cL : ℝ) : ℝ := D / h * (bern s * cK - bern (-s) * cL)

/-- At zero jump the SG flux is the centred diffusion flux. -/
theorem sg_zero_jump (D h cK cL : ℝ) : sg D h 0 cK cL = D / h * (cK - cL) := by
  simp [sg, bern]

/-- The SG flux is zero on the discrete Boltzmann ratio `cL = cK e^{−s}`. -/
theorem sg_equilibrium (D h s cK : ℝ) : sg D h s cK (cK * Real.exp (-s)) = 0 := by
  unfold sg
  rw [bern_neg, Real.exp_neg]
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp
  ring

end Navier.Semantics.Electrolyte

/-- info: 'Navier.Semantics.Electrolyte.Binary.gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.gap_pos
/-- info: 'Navier.Semantics.Electrolyte.Binary.salt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.salt_pos
/-- info: 'Navier.Semantics.Electrolyte.Binary.face_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.face_current
/-- info: 'Navier.Semantics.Electrolyte.Binary.cation_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.cation_split
/-- info: 'Navier.Semantics.Electrolyte.Binary.anion_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.anion_split
/-- info: 'Navier.Semantics.Electrolyte.Binary.ambipolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.ambipolar
/-- info: 'Navier.Semantics.Electrolyte.Binary.ambipolar_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.ambipolar_face
/-- info: 'Navier.Semantics.Electrolyte.Binary.cation_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.cation_rate
/-- info: 'Navier.Semantics.Electrolyte.Binary.anion_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.anion_rate
/-- info: 'Navier.Semantics.Electrolyte.Binary.species_flow_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.Binary.species_flow_scaling
/-- info: 'Navier.Semantics.Electrolyte.charge_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.charge_rate
/-- info: 'Navier.Semantics.Electrolyte.log_mean_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.log_mean_loop
/-- info: 'Navier.Semantics.Electrolyte.bern_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.bern_neg
/-- info: 'Navier.Semantics.Electrolyte.bern_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.bern_pos
/-- info: 'Navier.Semantics.Electrolyte.sg_zero_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.sg_zero_jump
/-- info: 'Navier.Semantics.Electrolyte.sg_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.Electrolyte.sg_equilibrium
