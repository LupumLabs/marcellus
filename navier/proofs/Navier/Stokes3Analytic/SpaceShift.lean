import Navier.Stokes3Analytic.EnergyIdentity
import Navier.Stokes3Analytic.EnergyBasis

/-! Translation in space.

`shift L a w` multiplies mode `l` by `e^(i kappa_l . a)`, so it reconstructs the field translated
by `a`: `field L (shift L a w) x = field L w (x + a)` (`field_shift`). Not to be confused with
`Gluing.translate`, a shift in time.

The multiplier has modulus one, so every weighted norm and moment is invariant (`normRho`,
`energy`, `H`, `InX`, `InH`), and every coefficientwise map with a real multiplier commutes with it
(`highPart`, `viscous`, the heat action `S`, hence `free`, `forcing`, `duhamel`); support,
`MeanZero`, `Solenoidal` and `IsReal` are kept (`phase (-θ) = conj (phase θ)`). The bilinear term
is equivariant: `term L (shift x) (shift y) l m = e^(i kappa_l . a) term L x y l m` by
`kappa_(l - m) + kappa_m = kappa_l` (`pairing_add`), and the Leray projector is linear, so
`B L (shift x) (shift y) = shift (B L x y)` (`B_shift`). Hence `mild_shift`. On the path space
the shift is a linear isometry of `Seq` commuting with `ofSeq` (`shiftSeq`), which carries
`PathIn` (`pathIn_shift`) and with it `Solves` (`solves_shift`). `shift L 0 = id` and
`shift L (a + b) = shift L a ∘ shift L b`. -/

namespace Navier.Stokes3Analytic.SpaceShift

open Set Bilinear Mild Local Gluing Physical Energy EnergyIdentity Lattice
open Trace (phase norm_phase)

/-! ### Phases -/

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_neg (θ : ℝ) : phase (-θ) = starRingEnd ℂ (phase θ) := by
  rw [phase, phase, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem pairing_zero_right (L : Lengths) (l : Mode) : pairing L l 0 = 0 := by simp [pairing]

theorem pairing_add_right (L : Lengths) (l : Mode) (a b : Fin 3 → ℝ) :
    pairing L l (a + b) = pairing L l a + pairing L l b := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_neg_left (L : Lengths) (l : Mode) (a : Fin 3 → ℝ) :
    pairing L (-l) a = -pairing L l a := by
  simp only [pairing, kappa_neg, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem pairing_zero_left (L : Lengths) (a : Fin 3 → ℝ) : pairing L 0 a = 0 := by
  simp [pairing, kappa_zero]

/-! ### The shift -/

/-- The field translated by `a`: mode `l` times `e^(i kappa_l . a)`. -/
noncomputable def shift (L : Lengths) (a : Fin 3 → ℝ) (w : Coeff) : Coeff :=
  fun l => phase (pairing L l a) • w l

variable {L : Lengths}

theorem shift_apply (a : Fin 3 → ℝ) (w : Coeff) (l : Mode) :
    shift L a w l = phase (pairing L l a) • w l := rfl

theorem norm_shift (a : Fin 3 → ℝ) (w : Coeff) (l : Mode) : ‖shift L a w l‖ = ‖w l‖ := by
  rw [shift_apply, norm_smul, norm_phase, one_mul]

theorem shift_zero (w : Coeff) : shift L 0 w = w := by
  funext l
  rw [shift_apply, pairing_zero_right, phase_zero, one_smul]

theorem shift_add (a b : Fin 3 → ℝ) (w : Coeff) : shift L (a + b) w = shift L a (shift L b w) := by
  funext l
  rw [shift_apply, shift_apply, shift_apply, pairing_add_right, phase_add, mul_smul]

theorem shift_neg_shift (a : Fin 3 → ℝ) (w : Coeff) : shift L (-a) (shift L a w) = w := by
  rw [← shift_add, neg_add_cancel, shift_zero]

theorem shift_shift_neg (a : Fin 3 → ℝ) (w : Coeff) : shift L a (shift L (-a) w) = w := by
  rw [← shift_add, add_neg_cancel, shift_zero]

theorem shift_add_field (a : Fin 3 → ℝ) (w w' : Coeff) :
    shift L a (w + w') = shift L a w + shift L a w' := by
  funext l
  simp [shift_apply, smul_add]

theorem shift_sub (a : Fin 3 → ℝ) (w w' : Coeff) :
    shift L a (w - w') = shift L a w - shift L a w' := by
  funext l
  simp [shift_apply, smul_sub]

/-- The shift reconstructs the translated field. -/
theorem field_shift (a : Fin 3 → ℝ) (w : Coeff) (x : Fin 3 → ℝ) :
    field L (shift L a w) x = field L w (x + a) := by
  unfold field
  congr 1
  funext l
  rw [shift_apply, smul_smul, wave, wave, pairing_add_right, phase_add]

/-! ### Invariants -/

theorem normRho_shift (ρ : ℝ) (a : Fin 3 → ℝ) (w : Coeff) :
    normRho ρ L (shift L a w) = normRho ρ L w := by
  simp only [normRho, norm_shift]

theorem inX_shift {ρ : ℝ} (a : Fin 3 → ℝ) {w : Coeff} : InX ρ L (shift L a w) ↔ InX ρ L w := by
  simp only [InX, norm_shift]

theorem energy_shift (a : Fin 3 → ℝ) (w : Coeff) : energy (shift L a w) = energy w := by
  simp only [energy, norm_shift]

theorem H_shift (ρ : ℝ) (a : Fin 3 → ℝ) (w : Coeff) : H ρ L (shift L a w) = H ρ L w := by
  simp only [H, norm_shift]

theorem inH_shift {ρ : ℝ} (a : Fin 3 → ℝ) {w : Coeff} : InH ρ L (shift L a w) ↔ InH ρ L w := by
  simp only [InH, norm_shift]

theorem supported_shift {Λ : AddSubgroup Mode} (a : Fin 3 → ℝ) {w : Coeff} (hw : Supported Λ w) :
    Supported Λ (shift L a w) := fun l hl => by rw [shift_apply, hw l hl, smul_zero]

theorem finiteSupport_shift {s : Finset Mode} (a : Fin 3 → ℝ) {w : Coeff} (hw : FiniteSupport s w) :
    FiniteSupport s (shift L a w) := fun l hl => by rw [shift_apply, hw l hl, smul_zero]

theorem meanZero_shift (a : Fin 3 → ℝ) {w : Coeff} (hw : MeanZero w) : MeanZero (shift L a w) := by
  show shift L a w 0 = 0
  rw [shift_apply, show w 0 = 0 from hw, smul_zero]

theorem solenoidal_shift (a : Fin 3 → ℝ) {w : Coeff} (hw : Solenoidal L w) :
    Solenoidal L (shift L a w) := fun l => by
  have e : ∑ i, ((kappa L l i : ℝ) : ℂ) * shift L a w l i =
      phase (pairing L l a) * ∑ i, ((kappa L l i : ℝ) : ℂ) * w l i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [shift_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [e, hw l, mul_zero]

theorem isReal_shift (a : Fin 3 → ℝ) {w : Coeff} (hw : IsReal w) : IsReal (shift L a w) :=
  fun l i => by
    simp only [shift_apply, PiLp.smul_apply, smul_eq_mul, pairing_neg_left, phase_neg, hw l i,
      map_mul]

theorem highPart_shift (N : ℝ) (a : Fin 3 → ℝ) (w : Coeff) :
    highPart L N (shift L a w) = shift L a (highPart L N w) := by
  funext l
  simp only [highPart, shift_apply]
  split_ifs <;> simp

theorem viscous_shift (nu : ℝ) (a : Fin 3 → ℝ) (w : Coeff) :
    viscous nu L (shift L a w) = shift L a (viscous nu L w) := by
  funext l
  simp only [viscous, shift_apply]
  exact smul_comm _ _ _

/-! ### The bilinear term -/

theorem leray_smul (l : Mode) (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    leray L l (c • v) = c • leray L l v := by
  unfold leray
  split_ifs
  · rw [smul_zero]
  · rw [inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

theorem term_shift (a : Fin 3 → ℝ) (x y : Coeff) (l m : Mode) :
    term L (shift L a x) (shift L a y) l m = phase (pairing L l a) • term L x y l m := by
  have hp : phase (pairing L l a) = phase (pairing L (l - m) a) * phase (pairing L m a) := by
    rw [← phase_add, ← Momentum.pairing_add, sub_add_cancel]
  rw [term, term, shift_apply, shift_apply, EnergyBasis.dot_smul, hp]
  simp only [smul_smul]
  congr 1
  ring

theorem convolve_shift (a : Fin 3 → ℝ) (x y : Coeff) (l : Mode) :
    convolve L (shift L a x) (shift L a y) l = phase (pairing L l a) • convolve L x y l := by
  simp only [convolve, term_shift]
  exact tsum_const_smul'' _

theorem B_shift (a : Fin 3 → ℝ) (x y : Coeff) :
    B L (shift L a x) (shift L a y) = shift L a (B L x y) := by
  funext l
  simp only [B, convolve_shift, leray_smul, shift_apply]

/-! ### The mild map -/

theorem S_shift (nu t : ℝ) (a : Fin 3 → ℝ) (w : Coeff) :
    S nu t L (shift L a w) = shift L a (S nu t L w) := by
  funext l
  simp only [S, shift_apply]
  exact smul_comm _ _ _

theorem free_shift (nu : ℝ) (a : Fin 3 → ℝ) (u0 : Coeff) (t : ℝ) :
    free nu L (shift L a u0) t = shift L a (free nu L u0 t) := S_shift nu t a u0

theorem forcing_shift (nu : ℝ) (a : Fin 3 → ℝ) (g : ℝ → Coeff) (t : ℝ) :
    forcing nu L (fun s => shift L a (g s)) t = shift L a (forcing nu L g t) := by
  funext l
  simp only [forcing, shift_apply]
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ => smul_comm _ _ _

theorem duhamel_shift (nu : ℝ) (a : Fin 3 → ℝ) (u v : ℝ → Coeff) (t : ℝ) :
    duhamel nu L (fun s => shift L a (u s)) (fun s => shift L a (v s)) t =
      shift L a (duhamel nu L u v t) := by
  funext l
  simp only [duhamel, B_shift, shift_apply]
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ => smul_comm _ _ _

/-- The mild map commutes with the shift. -/
theorem mild_shift (nu : ℝ) (a : Fin 3 → ℝ) (u0 : Coeff) (g u : ℝ → Coeff) (t : ℝ) :
    mild nu L (shift L a u0) (fun s => shift L a (g s)) (fun s => shift L a (u s)) t =
      shift L a (mild nu L u0 g u t) := by
  rw [mild, mild, free_shift, forcing_shift, duhamel_shift, shift_sub, shift_add_field]

/-! ### Paths -/

/-- The shift on `Seq = ℓ¹(Mode; ℂ³)`. -/
noncomputable def shiftSeq (L : Lengths) (a : Fin 3 → ℝ) (y : Seq) : Seq :=
  ⟨fun l => phase (pairing L l a) • y l, by
    refine memℓp_norm_iff.1 ?_
    have e : (fun l => ‖phase (pairing L l a) • y l‖) = fun l => ‖y l‖ := funext fun l => by
      rw [norm_smul, norm_phase, one_mul]
    rw [e]
    exact memℓp_norm_iff.2 y.2⟩

theorem shiftSeq_apply (a : Fin 3 → ℝ) (y : Seq) (l : Mode) :
    shiftSeq L a y l = phase (pairing L l a) • y l := rfl

theorem norm_shiftSeq (a : Fin 3 → ℝ) (y : Seq) : ‖shiftSeq L a y‖ = ‖y‖ := by
  have hp : 0 < (1 : ENNReal).toReal := by simp
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  simp only [shiftSeq_apply, norm_smul, norm_phase, one_mul]

theorem isometry_shiftSeq (a : Fin 3 → ℝ) : Isometry (shiftSeq L a) := by
  refine Isometry.of_dist_eq fun y y' => ?_
  have e : shiftSeq L a y - shiftSeq L a y' = shiftSeq L a (y - y') := lp.ext (funext fun l => by
    simp [shiftSeq_apply, smul_sub])
  rw [dist_eq_norm, dist_eq_norm, e, norm_shiftSeq]

theorem ofSeq_shiftSeq (ρ : ℝ) (a : Fin 3 → ℝ) (y : Seq) :
    ofSeq ρ L (shiftSeq L a y) = shift L a (ofSeq ρ L y) := by
  funext l
  simp only [ofSeq, shift_apply, shiftSeq_apply]
  exact smul_comm _ _ _

theorem pathIn_shift {ρ δ : ℝ} (a : Fin 3 → ℝ) {u : ℝ → Coeff} (path : PathIn ρ L δ u) :
    PathIn ρ L δ fun t => shift L a (u t) := by
  obtain ⟨y, cy, ey⟩ := path
  exact ⟨fun t => shiftSeq L a (y t), (isometry_shiftSeq a).continuous.comp_continuousOn cy,
    fun s hs => by rw [ofSeq_shiftSeq, ← ey s hs]⟩

/-- A shifted solution solves from the shifted datum with the shifted forcing. -/
theorem solves_shift {nu ρ M T : ℝ} (a : Fin 3 → ℝ) {u0 : Coeff} {g u : ℝ → Coeff}
    (sol : Solves nu ρ L M u0 g T u) :
    Solves nu ρ L M (shift L a u0) (fun s => shift L a (g s)) T fun t => shift L a (u t) := by
  refine ⟨pathIn_shift a sol.1, fun t ht => ?_⟩
  obtain ⟨r, m, s, b, e⟩ := sol.2 t ht
  refine ⟨isReal_shift a r, meanZero_shift a m, solenoidal_shift a s, ?_, ?_⟩
  · rwa [normRho_shift]
  · rw [mild_shift, ← e]

end Navier.Stokes3Analytic.SpaceShift

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.SpaceShift.field_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SpaceShift.field_shift

/-- info: 'Navier.Stokes3Analytic.SpaceShift.isReal_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SpaceShift.isReal_shift

/-- info: 'Navier.Stokes3Analytic.SpaceShift.B_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SpaceShift.B_shift

/-- info: 'Navier.Stokes3Analytic.SpaceShift.mild_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SpaceShift.mild_shift

/-- info: 'Navier.Stokes3Analytic.SpaceShift.pathIn_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SpaceShift.pathIn_shift

/-- info: 'Navier.Stokes3Analytic.SpaceShift.solves_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SpaceShift.solves_shift
