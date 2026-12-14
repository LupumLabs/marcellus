import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two complex polarizations of the same spatial Fourier mode acquire a common
phase under translation. The Hermitian Gram matrix compares the coefficient
pairs up to translation, including when either component vanishes. -/

namespace Navier.ObservationCertificates.TranslationOrbit

open scoped ComplexConjugate

noncomputable section

abbrev Amplitudes := ℂ × ℂ

def energy (z : Amplitudes) : ℝ := Complex.normSq z.1 + Complex.normSq z.2

def rotate (c : Circle) (z : Amplitudes) : Amplitudes := (c * z.1, c * z.2)

def overlap (z w : Amplitudes) : ℂ := z.1 * conj w.1 + z.2 * conj w.2

/-- Squared Euclidean error, summing the squared moduli of the two differences. -/
def squaredError (z w : Amplitudes) : ℝ := energy (z - w)

/-- The minimum squared Euclidean coefficient error over a common phase. -/
def orbitSquared (z w : Amplitudes) : ℝ := energy z + energy w - 2 * ‖overlap z w‖

def distance (z w : Amplitudes) : ℝ := Real.sqrt (orbitSquared z w)

def coefficient (z : Amplitudes) : Bool → ℂ
  | false => z.1
  | true => z.2

/-- The two-by-two Hermitian matrix `z z*`. -/
def gram (z : Amplitudes) (i j : Bool) : ℂ := coefficient z i * conj (coefficient z j)

/-- Squared Frobenius distance between the two observed matrices. -/
def gramSquared (z w : Amplitudes) : ℝ := ∑ i, ∑ j, Complex.normSq (gram z i j - gram w i j)

def gramDistance (z w : Amplitudes) : ℝ := Real.sqrt (gramSquared z w)

theorem energy_nonneg (z : Amplitudes) : 0 ≤ energy z :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

@[simp] theorem energy_rotate (c : Circle) (z : Amplitudes) : energy (rotate c z) = energy z := by
  simp [energy, rotate]

private theorem unit_mul_conj (c : Circle) : (c : ℂ) * conj (c : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

private theorem coefficient_rotate (c : Circle) (z : Amplitudes) (i : Bool) :
    coefficient (rotate c z) i = c * coefficient z i := by cases i <;> rfl

theorem gram_rotate (c : Circle) (z : Amplitudes) : gram (rotate c z) = gram z := by
  funext i j
  simp only [gram, coefficient_rotate, map_mul]
  calc
    _ = ((c : ℂ) * conj (c : ℂ)) * (coefficient z i * conj (coefficient z j)) := by ring
    _ = _ := by rw [unit_mul_conj, one_mul]

theorem squaredError_rotate (z w : Amplitudes) (c : Circle) :
    squaredError z (rotate c w) = energy z + energy w - 2 * (overlap z w * conj (c : ℂ)).re := by
  simp only [squaredError, energy, rotate, Prod.fst_sub, Prod.snd_sub, Complex.normSq_sub,
    map_mul, Circle.normSq_coe, one_mul, overlap, add_mul, Complex.add_re]
  rw [show z.1 * (conj (c : ℂ) * conj w.1) = z.1 * conj w.1 * conj (c : ℂ) by ring,
    show z.2 * (conj (c : ℂ) * conj w.2) = z.2 * conj w.2 * conj (c : ℂ) by ring]
  ring

/-- At zero overlap `arg 0 = 0` selects phase one. The polar identity also
holds there, so all phases have the same cost. -/
def aligningPhase (z w : Amplitudes) : Circle := Circle.exp (overlap z w).arg

private theorem align (u : ℂ) : (u * conj ((Circle.exp u.arg : Circle) : ℂ)).re = ‖u‖ := by
  let c : Circle := Circle.exp u.arg
  have polar : (‖u‖ : ℂ) * (c : ℂ) = u := Complex.norm_mul_exp_arg_mul_I u
  change (u * conj (c : ℂ)).re = ‖u‖
  have he : u * conj (c : ℂ) = (‖u‖ : ℂ) := calc
    _ = ((‖u‖ : ℂ) * (c : ℂ)) * conj (c : ℂ) := congrArg (· * conj (c : ℂ)) polar.symm
    _ = _ := by rw [mul_assoc, unit_mul_conj, mul_one]
  exact congrArg Complex.re he

theorem aligned_error (z w : Amplitudes) :
    squaredError z (rotate (aligningPhase z w) w) = orbitSquared z w := by
  rw [squaredError_rotate, aligningPhase, align, orbitSquared]

theorem orbit_le_error (z w : Amplitudes) (c : Circle) :
    orbitSquared z w ≤ squaredError z (rotate c w) := by
  have le := Complex.re_le_norm (overlap z w * conj (c : ℂ))
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one] at le
  rw [orbitSquared, squaredError_rotate]
  linarith

theorem orbitSquared_nonneg (z w : Amplitudes) : 0 ≤ orbitSquared z w := by
  rw [← aligned_error]
  exact energy_nonneg _

theorem orbit_minimum (z w : Amplitudes) :
    IsLeast (Set.range (fun c : Circle => Real.sqrt (squaredError z (rotate c w))))
      (distance z w) := by
  refine ⟨⟨aligningPhase z w, ?_⟩, ?_⟩
  · exact congrArg Real.sqrt (aligned_error z w)
  · rintro _ ⟨c, rfl⟩
    exact Real.sqrt_le_sqrt (orbit_le_error z w c)

theorem zero_overlap (z w : Amplitudes) (h : overlap z w = 0) (c : Circle) :
    squaredError z (rotate c w) = energy z + energy w := by simp [squaredError_rotate, h]

theorem gramSquared_eq (z w : Amplitudes) :
    gramSquared z w = (energy z)^2 + (energy w)^2 - 2 * Complex.normSq (overlap z w) := by
  simp only [gramSquared, Fintype.sum_bool, gram, coefficient, energy, overlap,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring

theorem gramSquared_nonneg (z w : Amplitudes) : 0 ≤ gramSquared z w := by
  apply Finset.sum_nonneg
  exact fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

private theorem squaredError_eq_zero {z w : Amplitudes} (h : squaredError z w = 0) : z = w := by
  change Complex.normSq (z.1 - w.1) + Complex.normSq (z.2 - w.2) = 0 at h
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp h
  exact Prod.ext (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h₁))
    (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h₂))

/-- Equality of the full Gram records distinguishes common-phase orbits, for
all amplitudes including the zero vector. -/
theorem gram_eq_iff (z w : Amplitudes) : gram z = gram w ↔ ∃ c : Circle, z = rotate c w := by
  constructor
  · intro h
    have diag (i : Bool) : Complex.normSq (coefficient z i) = Complex.normSq (coefficient w i) := by
      exact Complex.ofReal_inj.mp (by simpa only [gram, Complex.mul_conj] using congrFun (congrFun h i) i)
    have he : energy z = energy w := congrArg₂ (· + ·) (diag false) (diag true)
    have hg : gramSquared z w = 0 := by simp [gramSquared, h]
    rw [gramSquared_eq, he, Complex.normSq_eq_norm_sq] at hg
    have habs : ‖overlap z w‖ = energy w :=
      (sq_eq_sq₀ (norm_nonneg _) (energy_nonneg _)).mp (by linarith)
    refine ⟨aligningPhase z w, squaredError_eq_zero ?_⟩
    rw [aligned_error, orbitSquared, he, habs]
    ring
  · rintro ⟨c, rfl⟩
    exact gram_rotate c w

/-- Every common unit rotation is induced by a real spatial translation. -/
theorem gram_eq_iff_translation (z w : Amplitudes) :
    gram z = gram w ↔ ∃ θ : ℝ, z = rotate (Circle.exp θ) w := by
  rw [gram_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
    exact ⟨θ, hc⟩
  · rintro ⟨θ, hθ⟩
    exact ⟨Circle.exp θ, hθ⟩

/-- The exact squared norm relation for unit pairs, including zero overlap. -/
theorem unit_gram_identity (z w : Amplitudes) (hz : energy z = 1) (hw : energy w = 1) :
    gramDistance z w ^ 2 = (1 + ‖overlap z w‖) * distance z w ^ 2 := by
  rw [gramDistance, distance, Real.sq_sqrt (gramSquared_nonneg _ _),
    Real.sq_sqrt (orbitSquared_nonneg _ _), gramSquared_eq, orbitSquared,
    Complex.normSq_eq_norm_sq, hz, hw]
  ring

/-- A translation-invariant Gram error bounds the best aligned coefficient
error within a factor √2 on the unit sphere. -/
theorem unit_gram_bounds (z w : Amplitudes) (hz : energy z = 1) (hw : energy w = 1) :
    distance z w ≤ gramDistance z w ∧ gramDistance z w ≤ Real.sqrt 2 * distance z w := by
  have h := unit_gram_identity z w hz hw
  have hd : 0 ≤ distance z w := Real.sqrt_nonneg _
  have hg : 0 ≤ gramDistance z w := Real.sqrt_nonneg _
  have ho := orbitSquared_nonneg z w
  rw [orbitSquared, hz, hw] at ho
  have hu : ‖overlap z w‖ ≤ 1 := by linarith
  constructor
  · apply (sq_le_sq₀ hd hg).mp
    nlinarith [mul_nonneg (norm_nonneg (overlap z w)) (sq_nonneg (distance z w))]
  · apply (sq_le_sq₀ hg (mul_nonneg (Real.sqrt_nonneg _) hd)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (distance z w))]

/-- Relative phase between waves at spatial frequencies one and two. -/
def mixedInvariant (z : Amplitudes) : ℂ := z.1^2 * conj z.2

def rotateHarmonics (c : Circle) (z : Amplitudes) : Amplitudes := (c * z.1, (c : ℂ)^2 * z.2)

theorem mixedInvariant_rotate (c : Circle) (z : Amplitudes) :
    mixedInvariant (rotateHarmonics c z) = mixedInvariant z := by
  simp only [mixedInvariant, rotateHarmonics, map_mul, map_pow]
  calc
    _ = ((c : ℂ) * conj (c : ℂ))^2 * (z.1^2 * conj z.2) := by ring
    _ = _ := by rw [unit_mul_conj, one_pow, one_mul]

/-- A common translation for modes one and two cannot erase the sign of the
second wave while preserving the first. Both separate powers coincide. -/
theorem separate_power_control :
    (Complex.normSq (1 : ℂ), Complex.normSq (1 : ℂ)) =
      (Complex.normSq (1 : ℂ), Complex.normSq (-1 : ℂ)) ∧
      ¬ ∃ c : Circle, ((1, -1) : Amplitudes) = rotateHarmonics c (1, 1) := by
  constructor
  · simp
  · rintro ⟨c, h⟩
    have he := (congrArg mixedInvariant h).trans (mixedInvariant_rotate c (1,1))
    norm_num [mixedInvariant] at he

/-- The two transverse velocity components of a one-frequency real shear at
unit decay factor. -/
def shear (z : Amplitudes) (x : ℝ) : ℝ × ℝ :=
  ((z.1 * (Circle.exp x : ℂ)).re, (z.2 * (Circle.exp x : ℂ)).re)

theorem shear_translate (z : Amplitudes) (x θ : ℝ) :
    shear z (x+θ) = shear (rotate (Circle.exp θ) z) x := by
  simp [shear, rotate, Circle.exp_add, mul_comm, mul_left_comm]

/-- The unit sphere in the two complex polarizations, with its subspace topology. -/
abbrev UnitAmplitudes := {z : Amplitudes // energy z = 1}

def unitRotate (c : Circle) (z : UnitAmplitudes) : UnitAmplitudes :=
  ⟨rotate c z.1, (energy_rotate c z.1).trans z.2⟩

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private def boundary (c : Circle) : Disk :=
  ⟨(c : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe c).le⟩

private theorem continuous_boundary : Continuous boundary :=
  Continuous.subtype_mk continuous_subtype_val _

/-- The hemisphere fills the orbit through (1,0) by the closed complex disk. -/
private def hemisphere (w : Disk) : UnitAmplitudes :=
  ⟨((w : ℂ), (Real.sqrt (1 - Complex.normSq (w : ℂ)) : ℝ)), by
    have hn : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hq : Complex.normSq (w : ℂ) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (w : ℂ)]
    simp only [energy, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (sub_nonneg.mpr hq)]
    ring⟩

private theorem continuous_hemisphere : Continuous hemisphere := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_const.sub
      (Complex.continuous_normSq.comp continuous_subtype_val))))

private def north : UnitAmplitudes := ⟨(1, 0), by simp [energy]⟩

private theorem hemisphere_boundary (c : Circle) : hemisphere (boundary c) = unitRotate c north := by
  apply Subtype.ext
  simp [hemisphere, boundary, unitRotate, north, rotate]

/-- The boundary identity would lift from the disk to the real phase line.
Along the boundary its lift starting at zero must be both periodic and `t ↦ t`. -/
private theorem no_boundary_extension (f : C(Disk, Circle))
    (hb : ∀ c : Circle, f (boundary c) = c) : False := by
  have convex := convex_closedBall (0 : ℂ) (1 : ℝ)
  letI : ContractibleSpace Disk := convex.contractibleSpace ⟨_, (boundary 1).2⟩
  letI : LocPathConnectedSpace Disk := convex.locPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (boundary 1) 0 (by rw [Circle.exp_zero, hb])
  let angle : ℝ → ℝ := fun t => g (boundary (Circle.exp t))
  have cont : Continuous angle := g.continuous.comp (continuous_boundary.comp Circle.exp.continuous)
  have lift_eq : Circle.exp ∘ angle = Circle.exp ∘ id := by
    funext t
    exact (congrFun hg (boundary (Circle.exp t))).trans (hb _)
  have starts : angle 0 = id 0 := by simpa [angle] using hg0
  have equals := Circle.isCoveringMap_exp.eq_of_comp_eq cont continuous_id lift_eq 0 starts
  have period : angle (2 * Real.pi) = angle 0 := by simp [angle]
  rw [equals] at period
  exact (ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos)) period

/-- A continuous choice of absolute phase cannot transform equivariantly under
all common translations on the unit sphere in ℂ². -/
theorem no_continuous_phase :
    ¬ ∃ p : C(UnitAmplitudes, Circle), ∀ (c : Circle) (z : UnitAmplitudes),
      p (unitRotate c z) = c * p z := by
  rintro ⟨p, hp⟩
  let f : C(Disk, Circle) := ⟨fun w => p (hemisphere w) / p north,
    (p.continuous.comp continuous_hemisphere).div' continuous_const⟩
  apply no_boundary_extension f
  intro c
  change p (hemisphere (boundary c)) / p north = c
  rw [hemisphere_boundary, hp, mul_div_cancel_right]

end

end Navier.ObservationCertificates.TranslationOrbit
