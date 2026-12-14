import Mhd.Helicity.HelicityRestriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite-horizon Hall guide exchange on the six-layer strip

The two triples are the coefficients of the two transverse fields on the three
discarded axial pairs. Their squared lengths sum to one at total energy four.
The joint moment image is a closed disk. The native stencil gives two rotating
modal rows whose relative phase determines the signed guide rate. Global strip
solutions realize every point of the disk, so the endpoint bounds for the shared
coarse record are attained.
-/

namespace Mhd.HelicityContinuationMoments

noncomputable section

open Mhd.HallAdjoint (Triple dot)

/-- Symmetric form from the interaction of the two rotating strip sectors. -/
def Q (u : Triple) : Triple :=
  ((u.1 - u.2.1) / 2, (u.2.2 - u.1) / 2, (u.2.1 - u.2.2) / 2)

/-- Skew form from the same interaction, acting on the other polarization. -/
def S (u : Triple) : Triple :=
  ((u.2.2 - u.2.1) / 2, (u.1 - u.2.2) / 2, (u.2.1 - u.1) / 2)

/-- Orthogonal projection away from the three-pair constant vector. -/
def centered (u : Triple) : Triple :=
  let m := (u.1 + u.2.1 + u.2.2) / 3
  (u.1 - m, u.2.1 - m, u.2.2 - m)

theorem form_identities (u v : Triple) :
    dot u (Q v) = dot (Q u) v ∧ dot u (S v) = -dot (S u) v ∧
    Q (Q u) = (3 / 4 : ℝ) • centered u ∧ S (S u) = (-3 / 4 : ℝ) • centered u ∧
    Q (S u) = -S (Q u) := by
  obtain ⟨u₀, u₁, u₂⟩ := u
  obtain ⟨v₀, v₁, v₂⟩ := v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dot, Q, S, centered, Prod.ext_iff, smul_eq_mul] <;>
    (repeat' apply And.intro) <;> ring

def mass (u v : Triple) : ℝ := dot u u + dot v v

def momentA (u v : Triple) : ℝ := dot u (Q u) + dot v (Q v)

def momentB (u v : Triple) : ℝ := 2 * dot u (S v)

private def firstCoord (u : Triple) : ℝ := u.1 - u.2.2
private def secondCoord (u : Triple) : ℝ := u.1 - 2 * u.2.1 + u.2.2
private def sumCoord (u : Triple) : ℝ := u.1 + u.2.1 + u.2.2
private def pairSq (a b : ℝ) : ℝ := a ^ 2 + b ^ 2

private theorem coord_identities (u v : Triple) :
    let p := pairSq (firstCoord u) (firstCoord v)
    let q := pairSq (secondCoord u) (secondCoord v)
    let k := pairSq (sumCoord u) (sumCoord v)
    4 * (momentA u v ^ 2 + momentB u v ^ 2) = p * q ∧
    mass u v = p / 2 + q / 6 + k / 3 := by
  dsimp [momentA, momentB, Q, S, mass, dot, firstCoord, secondCoord, sumCoord, pairSq]
  constructor <;> ring

private theorem disk_bound (u v : Triple) (hm : mass u v = 1) :
    momentA u v ^ 2 + momentB u v ^ 2 ≤ 3 / 4 := by
  let p := pairSq (firstCoord u) (firstCoord v)
  let q := pairSq (secondCoord u) (secondCoord v)
  let k := pairSq (sumCoord u) (sumCoord v)
  obtain ⟨hprod, hmass⟩ := coord_identities u v
  change 4 * (momentA u v ^ 2 + momentB u v ^ 2) = p * q at hprod
  change mass u v = p / 2 + q / 6 + k / 3 at hmass
  have hp : 0 ≤ p := by dsimp [p, pairSq]; positivity
  have hq : 0 ≤ q := by dsimp [q, pairSq]; positivity
  have hk : 0 ≤ k := by dsimp [k, pairSq]; positivity
  have hactive : p / 2 + q / 6 ≤ 1 := by linarith
  have hsquare : (p / 2 + q / 6) ^ 2 ≤ 1 ^ 2 := by
    gcongr
  nlinarith [sq_nonneg (p / 2 - q / 6)]

/-- All points of the closed disk have a strip start of mass one. The common
constant component in the explicit witness supplies the unused mass. -/
theorem moment_range (a b : ℝ) :
    (∃ u v : Triple, mass u v = 1 ∧ momentA u v = a ∧ momentB u v = b) ↔
      a ^ 2 + b ^ 2 ≤ 3 / 4 := by
  constructor
  · rintro ⟨u, v, hm, rfl, rfl⟩
    exact disk_bound u v hm
  · intro hab
    let d := (1 / 2 - 2 / 3 * (a ^ 2 + b ^ 2)) / 3
    have hd : 0 ≤ d := by dsimp [d]; linarith
    let t := Real.sqrt d
    have ht : t ^ 2 = d := Real.sq_sqrt hd
    refine ⟨(1 / 2 + a / 3 + t, -2 * a / 3 + t, -1 / 2 + a / 3 + t),
      (b / 3, -2 * b / 3, b / 3), ?_, ?_, ?_⟩
    · dsimp [mass, dot]
      dsimp [d] at ht
      nlinarith only [ht]
    · dsimp [momentA, dot, Q]; ring
    · dsimp [momentB, dot, S]; ring

/-- Any linear directional readout of the two signed checkpoint moments. -/
def readout (s c : ℝ) (u v : Triple) : ℝ := s * momentA u v + c * momentB u v

def radius (s c : ℝ) : ℝ := Real.sqrt (3 / 4 * (s ^ 2 + c ^ 2))

/-- The range includes both endpoints and all values between, including in
the zero direction. This also applies to supplied accepted Cayley phases. -/
theorem readout_range (s c x : ℝ) :
    (∃ u v : Triple, mass u v = 1 ∧ readout s c u v = x) ↔ |x| ≤ radius s c := by
  have hdir : 0 ≤ s ^ 2 + c ^ 2 := by positivity
  have hrad : radius s c ^ 2 = 3 / 4 * (s ^ 2 + c ^ 2) :=
    Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨u, v, hm, rfl⟩
    apply abs_le_of_sq_le_sq _ (show 0 ≤ radius s c from Real.sqrt_nonneg _)
    rw [hrad]
    have h := mul_le_mul_of_nonneg_right (disk_bound u v hm) hdir
    unfold readout
    nlinarith only [h, sq_nonneg (s * momentB u v - c * momentA u v)]
  · intro hx
    have hsq : x ^ 2 ≤ 3 / 4 * (s ^ 2 + c ^ 2) := by
      rw [← hrad, ← sq_abs x]
      gcongr
    rcases hdir.eq_or_lt with hz | hpos
    · have hzrad : radius s c = 0 := by simp [radius, ← hz]
      have hxzero : x = 0 := abs_nonpos_iff.mp (hx.trans_eq hzrad)
      obtain ⟨u, v, hm, ha, hb⟩ := (moment_range 0 0).mpr (by norm_num)
      exact ⟨u, v, hm, by simp [readout, ha, hb, hxzero]⟩
    · let d := s ^ 2 + c ^ 2
      have hd : d ≠ 0 := ne_of_gt hpos
      have hprod : (x * s / d) ^ 2 + (x * c / d) ^ 2 = x ^ 2 / d := by
        field_simp [hd]
        dsimp [d]
      have h_disk : (x * s / d) ^ 2 + (x * c / d) ^ 2 ≤ 3 / 4 := by
        rw [hprod]
        exact (div_le_iff₀ hpos).mpr hsq
      obtain ⟨u, v, hm, ha, hb⟩ := (moment_range _ _).mpr h_disk
      refine ⟨u, v, hm, ?_⟩
      rw [readout, ha, hb]
      field_simp [hd]
      dsimp [d]

/-- A scalar candidate works for every compatible start exactly when its
absolute bias plus the centered radius fits the tolerance. -/
theorem minimax (s c candidate tolerance : ℝ) :
    (∀ u v : Triple, mass u v = 1 → |readout s c u v - candidate| ≤ tolerance) ↔
      radius s c + |candidate| ≤ tolerance := by
  have hr : 0 ≤ radius s c := Real.sqrt_nonneg _
  constructor
  · intro h
    obtain ⟨u, v, hm, hv⟩ := (readout_range s c (radius s c)).mpr (by rw [abs_of_nonneg hr])
    obtain ⟨u', v', hm', hv'⟩ :=
      (readout_range s c (-radius s c)).mpr (by rw [abs_neg, abs_of_nonneg hr])
    have h₁ := (abs_le.mp (h u v hm)).2
    have h₂ := (abs_le.mp (h u' v' hm')).1
    rw [hv] at h₁
    rw [hv'] at h₂
    rcases le_total 0 candidate with hc | hc
    · rw [abs_of_nonneg hc]; linarith
    · rw [abs_of_nonpos hc]; linarith
  · intro h u v hm
    calc
      |readout s c u v - candidate| ≤ |readout s c u v| + |candidate| :=
        abs_sub _ _
      _ ≤ radius s c + |candidate| := by
        gcongr
        exact (readout_range _ _ _).mp ⟨u, v, hm, rfl⟩
      _ ≤ tolerance := h

/-- Continuous relative-phase readout. The phase is `contrast * t / 2`. -/
def exchange (contrast t : ℝ) (u v : Triple) : ℝ :=
  readout (Real.sin (contrast * t / 2)) (Real.cos (contrast * t / 2) - 1) u v

theorem phase_radius (phase : ℝ) :
    radius (Real.sin phase) (Real.cos phase - 1) =
      Real.sqrt 3 * |Real.sin (phase / 2)| := by
  apply (sq_eq_sq₀ (show 0 ≤ radius _ _ from Real.sqrt_nonneg _) (by positivity)).mp
  rw [radius, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have hdouble := Real.cos_two_mul (phase / 2)
  rw [show 2 * (phase / 2) = phase by ring] at hdouble
  nlinarith only [Real.sin_sq_add_cos_sq phase, Real.sin_sq_add_cos_sq (phase / 2), hdouble]

theorem exchange_range (contrast t x : ℝ) :
    (∃ u v : Triple, mass u v = 1 ∧ exchange contrast t u v = x) ↔
      |x| ≤ Real.sqrt 3 * |Real.sin (contrast * t / 4)| := by
  unfold exchange
  rw [readout_range, phase_radius, show contrast * t / 2 / 2 = contrast * t / 4 by ring]

theorem exchange_initial_rate (contrast : ℝ) (u v : Triple) :
    HasDerivAt (fun t ↦ exchange contrast t u v) (contrast / 2 * momentA u v) 0 := by
  have hphase : HasDerivAt (fun t : ℝ ↦ contrast * t / 2) (contrast / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul contrast).div_const 2
  simpa [exchange, readout, Pi.add_apply] using!
    (hphase.sin.mul_const (momentA u v)).add
      ((hphase.cos.sub_const 1).mul_const (momentB u v))

/-- The signed third coefficient changes the second moment while preserving
the common mass and initial derivative. Its effect survives at finite phase. -/
theorem initial_rate_alias (contrast t : ℝ) :
    let u : Triple := (3 / 5, 0, 0)
    let vp : Triple := (0, 0, 4 / 5)
    let vm : Triple := (0, 0, -4 / 5)
    mass u vp = 1 ∧ mass u vm = 1 ∧
    momentA u vp = -7 / 50 ∧ momentA u vm = -7 / 50 ∧
    momentB u vp = 12 / 25 ∧ momentB u vm = -12 / 25 ∧
    HasDerivAt (fun z ↦ exchange contrast z u vp) (-7 * contrast / 100) 0 ∧
    HasDerivAt (fun z ↦ exchange contrast z u vm) (-7 * contrast / 100) 0 ∧
    |exchange contrast t u vp - exchange contrast t u vm| =
      24 / 25 * |Real.cos (contrast * t / 2) - 1| := by
  intro u vp vm
  have hAp : momentA u vp = -7 / 50 := by norm_num [u, vp, momentA, dot, Q]
  have hAm : momentA u vm = -7 / 50 := by norm_num [u, vm, momentA, dot, Q]
  have hBp : momentB u vp = 12 / 25 := by norm_num [u, vp, momentB, dot, S]
  have hBm : momentB u vm = -12 / 25 := by norm_num [u, vm, momentB, dot, S]
  refine ⟨by norm_num [u, vp, mass, dot], by norm_num [u, vm, mass, dot],
    hAp, hAm, hBp, hBm, ?_, ?_, ?_⟩
  · convert exchange_initial_rate contrast u vp using 1
    rw [hAp]; ring
  · convert exchange_initial_rate contrast u vm using 1
    rw [hAm]; ring
  · simp only [exchange, readout, hAp, hAm, hBp, hBm]
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 24 / 25 by norm_num), ← abs_mul]
    congr 1
    ring

section Native

open Mhd.HelicityRestriction.SixLayer (grid next restrictDensity nativeRecord)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.NativeHallGuide
open Matrix

abbrev Strip := Fin 6 → ℝ

def stripField (x y : Strip) : Density (Fin 6) := fun i ↦ (x i, y i, 1)

def hidden (u : Triple) : Strip := ![u.1, -u.1, u.2.1, -u.2.1, u.2.2, -u.2.2]

def coefficient (contrast : ℝ) : Strip := ![1, 1, 1 + contrast, 1 + contrast, 1, 1]

def centralDiff (x : Strip) (i : Fin 6) : ℝ := (x (next i) - x (next.symm i)) / 2

def smooth (x : Strip) (i : Fin 6) : ℝ :=
  (x (next.symm i) + 2 * x i + x (next i)) / 4

def generator (k x : Strip) : Strip := centralDiff (fun i ↦ k i * centralDiff x i)

private theorem xWrap : grid.wraps.x = Equiv.refl _ := rfl
private theorem yWrap : grid.wraps.y = Equiv.refl _ := rfl
private theorem zWrap : grid.wraps.z = next := rfl
private theorem stripSpacing : grid.spacing = (1, 1, 1) := rfl
private theorem stripVolume : grid.volume = 1 := by norm_num [Grid.volume, stripSpacing]

private theorem gathered_current (x y : Strip) (i : Fin 6) :
    gatherEdges grid (current grid (stripField x y)) i =
      (-centralDiff y i, centralDiff x i, 0) := by
  simp [gatherEdges, current, xWrap, yWrap, zWrap, stripSpacing, Module.End.mul_apply,
    Field.ofComponents, Field.x, Field.y, Field.z, stripField, centralDiff]

private theorem gathered_pairing (x y : Strip) (i : Fin 6) :
    gatherEdges grid (pairing grid (stripField x y)) i = (smooth x i, smooth y i, 1) := by
  simp [gatherEdges, pairing, scatter, gatherFaces, xWrap, yWrap, zWrap, Module.End.mul_apply,
    Field.ofComponents, Field.x, Field.y, Field.z, stripField, smooth, Prod.ext_iff]
  (repeat' apply And.intro) <;> ring

private theorem strip_electricField (k x y : Strip) :
    electricField grid k (stripField x y) = scatter grid (fun i ↦
      (k i * centralDiff x i, k i * centralDiff y i,
       -k i * (centralDiff x i * smooth x i + centralDiff y i * smooth y i))) := by
  unfold electricField
  congr 1
  funext i
  rw [gathered_current, gathered_pairing]
  simp [HallAdjoint.hallCross, Prod.ext_iff]
  ring

/-- Exact nonlinear native Faraday update on the invariant axial field, for
any sampled scalar coefficient and arbitrary transverse amplitudes. -/
theorem native_generator (k x y : Strip) :
    -(curl grid (electricField grid k (stripField x y))) =
      (fun i ↦ (generator k y i, -generator k x i, 0)) := by
  rw [strip_electricField]
  funext i
  simp [curl, scatter, xWrap, yWrap, zWrap, stripSpacing, Module.End.mul_apply, Field.ofComponents,
    Field.x, Field.y, Field.z, generator, centralDiff, Prod.ext_iff]
  (repeat' apply And.intro) <;> ring

/-- The signed strip total is twice the cell-volume-weighted sum of the six
layer contributions. Each contribution uses both native gathers. -/
theorem native_rate (k x y : Strip) :
    2 * wedge grid (electricField grid k (stripField x y)) (constant (0, 0, 1)) =
      2 * ∑ i, -k i * (centralDiff x i * smooth x i + centralDiff y i * smooth y i) := by
  rw [wedge_guide, strip_electricField, componentSums_scatter]
  simp [componentSums, dot, Field.z, stripVolume]

private theorem nextRow : ∀ i : Fin 6, next i = ![1, 2, 3, 4, 5, 0] i := by decide +kernel
private theorem prevRow : ∀ i : Fin 6, next.symm i = ![5, 0, 1, 2, 3, 4] i := by decide +kernel

theorem native_initial_rate (contrast : ℝ) (u v : Triple) :
    2 * wedge grid (electricField grid (coefficient contrast) (stripField (hidden u) (hidden v)))
      (constant (0, 0, 1)) = contrast / 2 * momentA u v := by
  rw [native_rate]
  simp [Fin.sum_univ_succ, centralDiff, smooth, coefficient, hidden, momentA, Q, dot, nextRow, prevRow]
  ring

/-- The sum and the two real modal readouts of one transverse strip array. The
slow row removes the even/odd stationary sector. The fast row is a signed
contrast across the two high-coefficient layers. -/
def stripSum (x : Strip) : ℝ := x 0 + x 1 + x 2 + x 3 + x 4 + x 5

private def slow (x : Strip) : ℝ := x 0 + x 5 - stripSum x / 3
private def fast (x : Strip) : ℝ := (x 3 + x 4) - (x 1 + x 2)

private def liveA (x y : Strip) : ℝ := (slow x * fast x + slow y * fast y) / 2
private def liveB (x y : Strip) : ℝ := (slow x * fast y - slow y * fast x) / 2

private theorem hidden_modes (u v : Triple) :
    stripSum (hidden u) = 0 ∧ liveA (hidden u) (hidden v) = momentA u v ∧
    liveB (hidden u) (hidden v) = momentB u v := by
  simp [stripSum, hidden, liveA, liveB, slow, fast, momentA, momentB, Q, S, dot]
  (repeat' apply And.intro) <;> ring

private theorem modal_generator (contrast : ℝ) (x : Strip) :
    let z := generator (coefficient contrast) x
    stripSum z = 0 ∧ slow z = -(3 / 4) * slow x ∧ fast z = -((3 + 2 * contrast) / 4) * fast x := by
  simp [stripSum, slow, fast, generator, coefficient, centralDiff, nextRow, prevRow]
  (repeat' apply And.intro) <;> ring

private theorem native_modal_rate (contrast : ℝ) (x y : Strip)
    (hx : stripSum x = 0) (hy : stripSum y = 0) :
    2 * wedge grid (electricField grid (coefficient contrast) (stripField x y))
      (constant (0, 0, 1)) = contrast / 2 * liveA x y := by
  rw [native_rate]
  simp [Fin.sum_univ_succ, centralDiff, smooth, coefficient, nextRow, prevRow, liveA, slow, fast,
    hx, hy]
  dsimp [stripSum] at hx hy
  linear_combination contrast / 4 * (x 1 + x 2 - x 3 - x 4) * hx +
    contrast / 4 * (y 1 + y 2 - y 3 - y 4) * hy

private theorem modal_derivs {x : ℝ → Strip} {dx : Strip} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun z ↦ x z i) (dx i) t) :
    HasDerivAt (fun z ↦ stripSum (x z)) (stripSum dx) t ∧
    HasDerivAt (fun z ↦ slow (x z)) (slow dx) t ∧
    HasDerivAt (fun z ↦ fast (x z)) (fast dx) t := by
  have hsum := (((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)
  exact ⟨hsum, ((h 0).add (h 5)).sub (hsum.div_const 3),
    ((h 3).add (h 4)).sub ((h 1).add (h 2))⟩

private theorem modal_neg (dx : Strip) :
    stripSum (-dx) = -stripSum dx ∧ slow (-dx) = -slow dx ∧ fast (-dx) = -fast dx := by
  simp [stripSum, slow, fast]
  (repeat' apply And.intro) <;> ring

/-- The component derivatives refer to the shared native electric field and curl. -/
def IsNativeSolution (contrast : ℝ) (x y : ℝ → Strip) : Prop := ∀ t i,
  let rhs := -(curl grid (electricField grid (coefficient contrast) (stripField (x t) (y t))))
  HasDerivAt (fun s ↦ x s i) (rhs i).1 t ∧ HasDerivAt (fun s ↦ y s i) (rhs i).2.1 t

private theorem solution_modes {contrast : ℝ} {x y : ℝ → Strip}
    (h : IsNativeSolution contrast x y) (t : ℝ) :
    HasDerivAt (fun z ↦ stripSum (x z)) 0 t ∧ HasDerivAt (fun z ↦ stripSum (y z)) 0 t ∧
    HasDerivAt (fun z ↦ liveA (x z) (y z)) (-(contrast / 2) * liveB (x t) (y t)) t ∧
    HasDerivAt (fun z ↦ liveB (x z) (y z)) (contrast / 2 * liveA (x t) (y t)) t := by
  have hf := h t
  simp only [native_generator] at hf
  obtain ⟨xs, xp, xq⟩ := modal_derivs (fun i ↦ (hf i).1)
  obtain ⟨ys, yp, yq⟩ := modal_derivs (dx := -generator (coefficient contrast) (x t))
    (fun i ↦ (hf i).2)
  obtain ⟨gy₀, gyp, gyq⟩ := modal_generator contrast (y t)
  obtain ⟨gx₀, gxp, gxq⟩ := modal_generator contrast (x t)
  obtain ⟨n₀, np, nq⟩ := modal_neg (generator (coefficient contrast) (x t))
  rw [gy₀] at xs
  rw [gyp] at xp
  rw [gyq] at xq
  rw [n₀, gx₀, neg_zero] at ys
  rw [np, gxp] at yp
  rw [nq, gxq] at yq
  refine ⟨xs, ys, ?_, ?_⟩
  · convert! ((xp.mul xq).add (yp.mul yq)).div_const 2 using 1
    dsimp [liveB]; ring
  · convert! ((xp.mul yq).sub (yp.mul xq)).div_const 2 using 1
    dsimp [liveA]; ring

private theorem const_at_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := is_const_of_deriv_eq_zero (fun z ↦ (h z).differentiableAt)
      (fun z ↦ (h z).deriv) t 0

private theorem rotation_coordinate {a b : ℝ → ℝ} {w : ℝ}
    (ha : ∀ t, HasDerivAt a (-w * b t) t) (hb : ∀ t, HasDerivAt b (w * a t) t) (t : ℝ) :
    a t = a 0 * Real.cos (w * t) - b 0 * Real.sin (w * t) := by
  have hphase (z : ℝ) : HasDerivAt (fun s ↦ w * s) w z := by
    simpa using (hasDerivAt_id z).const_mul w
  have hu (z : ℝ) : HasDerivAt (fun s ↦ a s * Real.cos (w * s) + b s * Real.sin (w * s)) 0 z := by
    convert! (((ha z).mul (hphase z).cos).add ((hb z).mul (hphase z).sin)) using 1
    ring
  have hv (z : ℝ) : HasDerivAt (fun s ↦ b s * Real.cos (w * s) - a s * Real.sin (w * s)) 0 z := by
    convert! (((hb z).mul (hphase z).cos).sub ((ha z).mul (hphase z).sin)) using 1
    ring
  have uh := const_at_zero hu t
  have vh := const_at_zero hv t
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, add_zero, sub_zero] at uh vh
  linear_combination (Real.cos (w * t)) * uh - (Real.sin (w * t)) * vh -
    a t * (Real.sin_sq_add_cos_sq (w * t))

private theorem solution_zero_cuts {contrast : ℝ} {x y : ℝ → Strip} (u v : Triple)
    (hx : x 0 = hidden u) (hy : y 0 = hidden v) (h : IsNativeSolution contrast x y) (t : ℝ) :
    stripSum (x t) = 0 ∧ stripSum (y t) = 0 := by
  have xs := const_at_zero (fun s ↦ (solution_modes h s).1) t
  have ys := const_at_zero (fun s ↦ (solution_modes h s).2.1) t
  exact ⟨xs.trans (hx ▸ (hidden_modes u v).1), ys.trans (hy ▸ (hidden_modes v u).1)⟩

/-- Along every solution of the native axial Hall ODE from the discarded-pair
initial state, the reduced exchange is a primitive of the *actual* native
harmonic guide rate. The zero origin fixes the cumulative integral. -/
theorem exchange_deriv_native {contrast : ℝ} {x y : ℝ → Strip} (u v : Triple)
    (hx : x 0 = hidden u) (hy : y 0 = hidden v) (h : IsNativeSolution contrast x y) (t : ℝ) :
    HasDerivAt (fun z ↦ exchange contrast z u v)
      (2 * wedge grid (electricField grid (coefficient contrast) (stripField (x t) (y t)))
        (constant (0, 0, 1))) t := by
  have hz := fun s ↦ solution_modes h s
  obtain ⟨xs, ys⟩ := solution_zero_cuts u v hx hy h t
  rw [native_modal_rate _ _ _ xs ys]
  have hr := rotation_coordinate (fun s ↦ (hz s).2.2.1) (fun s ↦ (hz s).2.2.2) t
  change liveA (x t) (y t) = liveA (x 0) (y 0) * _ - liveB (x 0) (y 0) * _ at hr
  rw [hx, hy, (hidden_modes u v).2.1, (hidden_modes u v).2.2] at hr
  rw [hr]
  have hphase : HasDerivAt (fun z : ℝ ↦ contrast * z / 2) (contrast / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul contrast).div_const 2
  convert! (hphase.sin.mul_const (momentA u v)).add
    ((hphase.cos.sub_const 1).mul_const (momentB u v)) using 1
  rw [show contrast / 2 * t = contrast * t / 2 by ring]
  ring

/-- Any native cumulative reading with the same signed derivative and zero
origin equals the two-moment exchange at every physical time. -/
theorem native_exchange {contrast : ℝ} {x y : ℝ → Strip} (u v : Triple)
    (hx : x 0 = hidden u) (hy : y 0 = hidden v) (h : IsNativeSolution contrast x y)
    (X : ℝ → ℝ) (h₀ : X 0 = 0) (hX : ∀ t, HasDerivAt X
      (2 * wedge grid (electricField grid (coefficient contrast) (stripField (x t) (y t)))
        (constant (0, 0, 1))) t) (t : ℝ) : X t = exchange contrast t u v := by
  have hd (s : ℝ) : HasDerivAt (fun z ↦ X z - exchange contrast z u v) 0 s := by
    simpa only [sub_self] using! (hX s).sub (exchange_deriv_native u v hx hy h s)
  have hconstant := const_at_zero hd t
  simpa [h₀, exchange, readout, sub_eq_zero] using hconstant

/-- A periodic edge primitive supported on the odd fine nodes. -/
def hiddenPrimitive (u v : Triple) : Density (Fin 6) :=
  ![(0, 0, 0), (v.1, -u.1, 0), (0, 0, 0), (v.2.1, -u.2.1, 0), (0, 0, 0), (v.2.2, -u.2.2, 0)]

private theorem hidden_curl (u v : Triple) :
    curl grid (hiddenPrimitive u v) = fun i ↦ (hidden u i, hidden v i, 0) := by
  funext i
  fin_cases i <;> simp [curl, xWrap, yWrap, zWrap, stripSpacing, nextRow, Field.ofComponents,
    Field.x, Field.y, Field.z, hiddenPrimitive, hidden]

private theorem hidden_energy (u v : Triple) :
    energy grid (stripField (hidden u) (hidden v)) = 3 + mass u v := by
  simp [energy, metricPair, stripVolume, HallAdjoint.Periodic.pair, dot, Fin.sum_univ_succ,
    stripField, hidden, mass]
  ring

/-- Every mass-one witness has precisely the shared native record, zero
initial helicity and a periodic primitive for its fluctuation. -/
theorem hidden_checkpoint (u v : Triple) :
    let b := stripField (hidden u) (hidden v)
    let a := hiddenPrimitive u v
    totalField grid (0, 0, 1) a = b ∧ divergence grid b = 0 ∧ helicity grid a = 0 ∧
    nativeRecord b = (constant (Site := Fin 3) (0, 0, 1), (0, 0, 1), 3 + mass u v) := by
  intro b a
  have hc := hidden_curl u v
  change curl grid a = _ at hc
  have htotal : totalField grid (0, 0, 1) a = b := by
    rw [totalField, hc]
    funext i
    simp [b, stripField, constant]
  refine ⟨htotal, ?_, ?_, ?_⟩
  · rw [← htotal, divergence_totalField]
  · rw [helicity, hc]
    simp [wedge, metricPair, gatherEdges, gatherFaces, xWrap, yWrap, zWrap, stripVolume,
      Module.End.mul_apply, HallAdjoint.Periodic.pair, dot, Field.ofComponents, Field.x,
      Field.y, Field.z, a, hiddenPrimitive, hidden, nextRow, Fin.sum_univ_succ]
    ring
  · have hr : restrictDensity b = constant (Site := Fin 3) (0, 0, 1) := by
      funext j
      fin_cases j <;> simp [restrictDensity, constant, b, stripField, hidden]
    rw [nativeRecord, hr, show energy grid b = 3 + mass u v from hidden_energy u v]
    simp [b, stripField, Fin.sum_univ_succ, hidden]

/-- Conversely, solenoidality, the retained guide and fine energy four force
exactly the three discarded pairs in each polarization. Thus the disk includes
every field sharing this physical checkpoint. -/
theorem checkpoint_iff (b : Density (Fin 6)) :
    (divergence grid b = 0 ∧
      nativeRecord b = (constant (Site := Fin 3) (0, 0, 1), (0, 0, 1), 4)) ↔
      ∃ u v : Triple, mass u v = 1 ∧ b = stripField (hidden u) (hidden v) := by
  constructor
  · rintro ⟨hd, hr⟩
    have hrestrict : restrictDensity b = _ := congrArg Prod.fst hr
    have henergy : energy grid b = 4 := congrArg (fun c ↦ c.2.2) hr
    have h₀ := congrFun hrestrict 0
    have h₁ := congrFun hrestrict 1
    have h₂ := congrFun hrestrict 2
    change (((b 0).1 + (b 1).1) / 2, ((b 0).2.1 + (b 1).2.1) / 2, (b 0).2.2) = (0, 0, 1) at h₀
    change (((b 2).1 + (b 3).1) / 2, ((b 2).2.1 + (b 3).2.1) / 2, (b 2).2.2) = (0, 0, 1) at h₁
    change (((b 4).1 + (b 5).1) / 2, ((b 4).2.1 + (b 5).2.1) / 2, (b 4).2.2) = (0, 0, 1) at h₂
    simp only [Prod.mk.injEq] at h₀ h₁ h₂
    have hz (i : Fin 6) : (b (next i)).2.2 = (b i).2.2 := by
      have hdi := congrFun hd i
      simpa [divergence, xWrap, yWrap, zWrap, stripSpacing, Field.z, sub_eq_zero] using hdi
    have hz₀ := hz 0
    have hz₂ := hz 2
    have hz₄ := hz 4
    simp [nextRow] at hz₀ hz₂ hz₄
    let u : Triple := ((b 0).1, (b 2).1, (b 4).1)
    let v : Triple := ((b 0).2.1, (b 2).2.1, (b 4).2.1)
    have hb : b = stripField (hidden u) (hidden v) := by
      funext i
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases i <;>
        simp [stripField, hidden, u, v] <;> linarith [h₀.1, h₀.2.1, h₀.2.2, h₁.1, h₁.2.1,
          h₁.2.2, h₂.1, h₂.2.1, h₂.2.2]
    rw [hb, hidden_energy] at henergy
    exact ⟨u, v, by linarith, hb⟩
  · rintro ⟨u, v, hm, rfl⟩
    obtain ⟨_, hd, _, hr⟩ := hidden_checkpoint u v
    rw [hm, show (3 : ℝ) + 1 = 4 by norm_num] at hr
    exact ⟨hd, hr⟩

/-- Synthesis from the alternating stationary amplitude, two slow amplitudes,
and two fast amplitudes. These five rows span the zero-mean six-layer strip. -/
private def synth (z a b c d : ℝ) : Strip :=
  ![z + 2 * a, -z + b + c, z - a + d, -z + b - c, z - a - d, -z - 2 * b]

private def stationaryAmp (u : Triple) := (u.1 + u.2.1 + u.2.2) / 3
private def slowAmp₁ (u : Triple) := (2 * u.1 - u.2.1 - u.2.2) / 6
private def slowAmp₂ (u : Triple) := (-u.1 - u.2.1 + 2 * u.2.2) / 6
private def fastAmp₁ (u : Triple) := (u.2.1 - u.1) / 2
private def fastAmp₂ (u : Triple) := (u.2.1 - u.2.2) / 2

private theorem synth_initial (u : Triple) :
    synth (stationaryAmp u) (slowAmp₁ u) (slowAmp₂ u) (fastAmp₁ u) (fastAmp₂ u) = hidden u := by
  funext i
  fin_cases i <;> simp [synth, hidden, stationaryAmp, slowAmp₁, slowAmp₂, fastAmp₁, fastAmp₂] <;> ring

private theorem synth_generator (contrast z a b c d : ℝ) :
    generator (coefficient contrast) (synth z a b c d) =
      synth 0 (-(3 / 4) * a) (-(3 / 4) * b) (-((3 + 2 * contrast) / 4) * c) (-((3 + 2 * contrast) / 4) * d) := by
  funext i
  fin_cases i <;> simp [generator, centralDiff, coefficient, nextRow, prevRow, synth] <;> ring

private theorem synth_neg (z a b c d : ℝ) :
    -(synth z a b c d) = synth (-z) (-a) (-b) (-c) (-d) := by
  funext i
  fin_cases i <;> simp [synth] <;> ring

private theorem synth_deriv {z a b c d : ℝ → ℝ} {dz da db dc dd t : ℝ}
    (hz : HasDerivAt z dz t) (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hc : HasDerivAt c dc t) (hd : HasDerivAt d dd t) (i : Fin 6) :
    HasDerivAt (fun s ↦ synth (z s) (a s) (b s) (c s) (d s) i) (synth dz da db dc dd i) t := by
  fin_cases i
  · exact hz.add (ha.const_mul 2)
  · exact (hz.neg.add hb).add hc
  · exact (hz.sub ha).add hd
  · exact (hz.neg.add hb).sub hc
  · exact (hz.sub ha).sub hd
  · exact hz.neg.sub (hb.const_mul 2)

private def rotX (w p q t : ℝ) := Real.cos (w * t) * p - Real.sin (w * t) * q
private def rotY (w p q t : ℝ) := Real.sin (w * t) * p + Real.cos (w * t) * q

private theorem rot_derivs (w p q t : ℝ) :
    HasDerivAt (rotX w p q) (-w * rotY w p q t) t ∧
    HasDerivAt (rotY w p q) (w * rotX w p q t) t := by
  have hw : HasDerivAt (fun s ↦ w * s) w t := by simpa using (hasDerivAt_id t).const_mul w
  constructor
  · convert! ((hw.cos.mul_const p).sub (hw.sin.mul_const q)) using 1
    unfold rotY; ring
  · convert! ((hw.sin.mul_const p).add (hw.cos.mul_const q)) using 1
    unfold rotX; ring

/-- Every pair of coefficient triples is attained by a global smooth native
solution. The construction covers zero contrast, where the two frequencies coincide. -/
theorem exists_native_solution (contrast : ℝ) (u v : Triple) :
    ∃ x y : ℝ → Strip, x 0 = hidden u ∧ y 0 = hidden v ∧ IsNativeSolution contrast x y := by
  let α : ℝ := 3 / 4
  let β : ℝ := (3 + 2 * contrast) / 4
  let x (t : ℝ) := synth (stationaryAmp u)
    (rotX α (slowAmp₁ u) (slowAmp₁ v) t) (rotX α (slowAmp₂ u) (slowAmp₂ v) t)
    (rotX β (fastAmp₁ u) (fastAmp₁ v) t) (rotX β (fastAmp₂ u) (fastAmp₂ v) t)
  let y (t : ℝ) := synth (stationaryAmp v)
    (rotY α (slowAmp₁ u) (slowAmp₁ v) t) (rotY α (slowAmp₂ u) (slowAmp₂ v) t)
    (rotY β (fastAmp₁ u) (fastAmp₁ v) t) (rotY β (fastAmp₂ u) (fastAmp₂ v) t)
  refine ⟨x, y, by simpa [x, rotX] using synth_initial u,
    by simpa [y, rotY] using synth_initial v, ?_⟩
  intro t i
  simp only [native_generator, x, y, synth_generator]
  have hp := rot_derivs α (slowAmp₁ u) (slowAmp₁ v) t
  have hq := rot_derivs α (slowAmp₂ u) (slowAmp₂ v) t
  have hr := rot_derivs β (fastAmp₁ u) (fastAmp₁ v) t
  have hs := rot_derivs β (fastAmp₂ u) (fastAmp₂ v) t
  refine ⟨synth_deriv (hasDerivAt_const t (stationaryAmp u)) hp.1 hq.1 hr.1 hs.1 i, ?_⟩
  change HasDerivAt _ ((-synth _ _ _ _ _) i) t
  rw [synth_neg]
  simpa only [neg_zero, neg_mul, neg_neg] using!
    synth_deriv (hasDerivAt_const t (stationaryAmp v)) hp.2 hq.2 hr.2 hs.2 i

/-- A physical continuous-time query binds the common start, actual native
Faraday trajectory, harmonic rate, and its zero history origin. -/
def NativeContinuation (contrast : ℝ) (u v : Triple) (X : ℝ → ℝ) : Prop :=
  ∃ x y : ℝ → Strip, x 0 = hidden u ∧ y 0 = hidden v ∧ IsNativeSolution contrast x y ∧
    X 0 = 0 ∧ ∀ t, HasDerivAt X
      (2 * wedge grid (electricField grid (coefficient contrast) (stripField (x t) (y t)))
        (constant (0, 0, 1))) t

/-- Both directions include native existence and uniqueness of the signed output. -/
theorem native_continuation_iff (contrast : ℝ) (u v : Triple) (X : ℝ → ℝ) :
    NativeContinuation contrast u v X ↔ X = fun t ↦ exchange contrast t u v := by
  constructor
  · rintro ⟨x, y, hx, hy, h, h₀, hX⟩
    funext t
    exact native_exchange u v hx hy h X h₀ hX t
  · rintro rfl
    obtain ⟨x, y, hx, hy, h⟩ := exists_native_solution contrast u v
    exact ⟨x, y, hx, hy, h, by simp [exchange, readout], exchange_deriv_native u v hx hy h⟩

/-- The entire closed interval is attained by native fine solutions at the
requested time. This includes the two extremal physical hidden starts. -/
theorem native_exchange_range (contrast t reading : ℝ) :
    (∃ u v : Triple, ∃ X : ℝ → ℝ, mass u v = 1 ∧ NativeContinuation contrast u v X ∧ X t = reading) ↔
      |reading| ≤ Real.sqrt 3 * |Real.sin (contrast * t / 4)| := by
  rw [← exchange_range]
  constructor
  · rintro ⟨u, v, X, hm, hX, ht⟩
    rw [(native_continuation_iff _ _ _ _).mp hX] at ht
    exact ⟨u, v, hm, ht⟩
  · rintro ⟨u, v, hm, ht⟩
    exact ⟨u, v, _, hm, (native_continuation_iff _ _ _ _).mpr rfl, ht⟩

/-- Exact acceptance test for a single scalar answer on the full shared strip
record at the requested horizon. In particular, zero is a minimax answer. -/
theorem native_minimax (contrast t candidate tolerance : ℝ) :
    (∀ (u v : Triple) (X : ℝ → ℝ), mass u v = 1 → NativeContinuation contrast u v X →
      |X t - candidate| ≤ tolerance) ↔
      Real.sqrt 3 * |Real.sin (contrast * t / 4)| + |candidate| ≤ tolerance := by
  have hm := minimax (Real.sin (contrast * t / 2)) (Real.cos (contrast * t / 2) - 1)
    candidate tolerance
  rw [phase_radius, show contrast * t / 2 / 2 = contrast * t / 4 by ring] at hm
  rw [← hm]
  constructor
  · intro h u v hw
    exact h u v _ hw ((native_continuation_iff _ _ _ _).mpr rfl)
  · intro h u v X hw hX
    rw [(native_continuation_iff _ _ _ _).mp hX]
    exact h u v hw

/-- Axial prefix at the lower vertex of a fine layer. -/
private def axialPrefix (x : Strip) (i : Fin 6) : ℝ := ∑ j, if j < i then x j else 0

/-- The periodic edge primitive with both transverse components anchored at
layer zero. Its curl recovers the fine fluctuation whenever both cuts vanish. -/
def stripPrimitive (x y : Strip) : Density (Fin 6) := fun i ↦ (axialPrefix y i, -axialPrefix x i, 0)

private def fluctuation (x y : Strip) : Density (Fin 6) := fun i ↦ (x i, y i, 0)

private theorem prefix_step (x : Strip) (hx : stripSum x = 0) (i : Fin 6) :
    axialPrefix x (next i) - axialPrefix x i = x i := by
  dsimp [stripSum] at hx
  fin_cases i <;> simp (config := { decide := true }) [axialPrefix, nextRow, Fin.sum_univ_succ]
  linarith

private theorem curl_stripPrimitive (x y : Strip) (hx : stripSum x = 0) (hy : stripSum y = 0) :
    curl grid (stripPrimitive x y) = fluctuation x y := by
  funext i
  simp [curl, stripPrimitive, xWrap, yWrap, zWrap, stripSpacing, fluctuation,
    Field.ofComponents, Field.x, Field.y, Field.z, Prod.ext_iff]
  constructor <;> linarith [prefix_step x hx i, prefix_step y hy i]

private theorem total_stripPrimitive (x y : Strip) (hx : stripSum x = 0) (hy : stripSum y = 0) :
    totalField grid (0, 0, 1) (stripPrimitive x y) = stripField x y := by
  rw [totalField, curl_stripPrimitive x y hx hy]
  funext i
  simp [fluctuation, constant, stripField]

/-- The endpoint quadratic agrees with any periodic primitive of this same
native field, so the anchoring of the axial prefix has no effect on the readout. -/
theorem helicity_of_strip_primitive (x y : Strip) (hx : stripSum x = 0) (hy : stripSum y = 0)
    (a : Density (Fin 6)) (ha : totalField grid (0, 0, 1) a = stripField x y) :
    helicity grid a = helicity grid (stripPrimitive x y) := by
  apply helicity_gauge_invariant
  exact add_right_cancel (ha.trans (total_stripPrimitive x y hx hy).symm)

private def prefixMean (x : Strip) (i : Fin 6) := (axialPrefix x i + axialPrefix x (next i)) / 2

private def primitivePair (x y p q : Strip) : ℝ :=
  ∑ i, (prefixMean y i * p i - prefixMean x i * q i)

private theorem native_primitive_pair (x y p q : Strip) :
    wedge grid (stripPrimitive x y) (fluctuation p q) = primitivePair x y p q := by
  simp [wedge, metricPair, stripVolume, gatherEdges, gatherFaces, xWrap, yWrap, zWrap,
    Module.End.mul_apply, HallAdjoint.Periodic.pair, Field.ofComponents, Field.x, Field.y,
    Field.z, dot, stripPrimitive, fluctuation, primitivePair, prefixMean]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem prefix_deriv {x : ℝ → Strip} {dx : Strip} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ x s i) (dx i) t) (i : Fin 6) :
    HasDerivAt (fun s ↦ axialPrefix (x s) i) (axialPrefix dx i) t := by
  unfold axialPrefix
  apply HasDerivAt.fun_sum
  intro j _
  by_cases hji : j < i
  · simpa [hji] using h j
  · simpa [hji] using hasDerivAt_const t (0 : ℝ)

private theorem prefixMean_deriv {x : ℝ → Strip} {dx : Strip} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ x s i) (dx i) t) (i : Fin 6) :
    HasDerivAt (fun s ↦ prefixMean (x s) i) (prefixMean dx i) t :=
  ((prefix_deriv h i).add (prefix_deriv h (next i))).div_const 2

private theorem primitivePair_deriv {x y : ℝ → Strip} {dx dy : Strip} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s ↦ y s i) (dy i) t) :
    HasDerivAt (fun s ↦ primitivePair (x s) (y s) (x s) (y s))
      (primitivePair dx dy (x t) (y t) + primitivePair (x t) (y t) dx dy) t := by
  have hd (i : Fin 6) := (((prefixMean_deriv hy i).mul (hx i)).sub
    ((prefixMean_deriv hx i).mul (hy i)))
  unfold primitivePair
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)).congr_deriv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem strip_wedge_add_left (a b c : Density (Fin 6)) :
    wedge grid (a + b) c = wedge grid a c + wedge grid b c := by
  simp [wedge, metricPair, stripVolume, HallAdjoint.Periodic.pair, dot, add_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem strip_wedge_add_right (a b c : Density (Fin 6)) :
    wedge grid a (b + c) = wedge grid a b + wedge grid a c := by
  simp [wedge, metricPair, stripVolume, HallAdjoint.Periodic.pair, dot, mul_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Change of the native fluctuation-helicity quadratic between two actual
fine magnetic states, with a periodic prefix primitive at each endpoint. -/
def helicityDifference (x y : ℝ → Strip) (t : ℝ) : ℝ :=
  helicity grid (stripPrimitive (x t) (y t)) - helicity grid (stripPrimitive (x 0) (y 0))

/-- Faraday's law makes the time derivative of the primitive plus the Hall EMF
curl-free. Wedge symmetry and zero total-field work therefore identify the
endpoint-helicity derivative with the signed harmonic guide total. -/
theorem helicityDifference_native {contrast : ℝ} {x y : ℝ → Strip} (u v : Triple)
    (hx : x 0 = hidden u) (hy : y 0 = hidden v) (h : IsNativeSolution contrast x y) :
    NativeContinuation contrast u v (helicityDifference x y) := by
  refine ⟨x, y, hx, hy, h, sub_self _, ?_⟩
  intro t
  let k := coefficient contrast
  let a := stripPrimitive (x t) (y t)
  let e := electricField grid k (stripField (x t) (y t))
  let dx := generator k (y t)
  let dy := -generator k (x t)
  let da := stripPrimitive dx dy
  have zeroCuts := solution_zero_cuts u v hx hy h
  have hb : curl grid a = fluctuation (x t) (y t) :=
    curl_stripPrimitive _ _ (zeroCuts t).1 (zeroCuts t).2
  have hdx : stripSum dx = 0 := (modal_generator contrast (y t)).1
  have hdy : stripSum dy = 0 := (modal_neg (generator k (x t))).1.trans
    (by rw [(modal_generator contrast (x t)).1, neg_zero])
  have hda : curl grid da = fluctuation dx dy := curl_stripPrimitive _ _ hdx hdy
  have hfar : curl grid da = -curl grid e := hda.trans (native_generator k (x t) (y t)).symm
  have hc := wedge_closed grid (da + e) a (by rw [map_add, hfar, neg_add_cancel])
  rw [strip_wedge_add_left] at hc
  have he := (electricField_orthogonal grid k (stripField (x t) (y t))).2
  change wedge grid e (stripField (x t) (y t)) = 0 at he
  rw [← total_stripPrimitive _ _ (zeroCuts t).1 (zeroCuts t).2, totalField,
    strip_wedge_add_right] at he
  have hd := h t
  simp only [native_generator] at hd
  have dH := primitivePair_deriv (dx := dx) (dy := dy) (fun i ↦ (hd i).1) (fun i ↦ (hd i).2)
  have H (s : ℝ) : helicity grid (stripPrimitive (x s) (y s)) =
      primitivePair (x s) (y s) (x s) (y s) := by
    rw [helicity, curl_stripPrimitive _ _ (zeroCuts s).1 (zeroCuts s).2, native_primitive_pair]
  unfold helicityDifference
  simp_rw [H]
  apply (dH.sub_const _).congr_deriv
  rw [← native_primitive_pair, ← native_primitive_pair, ← hb, ← hda]
  change wedge grid da (curl grid a) + wedge grid a (curl grid da) =
    2 * wedge grid e (constant (0, 0, 1))
  rw [wedge_curl_symmetric grid a da]
  linarith

/-- Endpoint identity for any two independently chosen native periodic
primitives. Only their curls at the two measured times are required. -/
theorem helicity_endpoints_eq_exchange {contrast : ℝ} {x y : ℝ → Strip} (u v : Triple)
    (hx : x 0 = hidden u) (hy : y 0 = hidden v) (h : IsNativeSolution contrast x y) (t : ℝ)
    (a₀ aT : Density (Fin 6)) (h₀ : totalField grid (0, 0, 1) a₀ = stripField (x 0) (y 0))
    (hT : totalField grid (0, 0, 1) aT = stripField (x t) (y t)) :
    helicity grid aT - helicity grid a₀ = exchange contrast t u v := by
  obtain ⟨xc₀, yc₀⟩ := solution_zero_cuts u v hx hy h 0
  obtain ⟨xcT, ycT⟩ := solution_zero_cuts u v hx hy h t
  rw [helicity_of_strip_primitive _ _ xc₀ yc₀ _ h₀, helicity_of_strip_primitive _ _ xcT ycT _ hT]
  exact congrFun ((native_continuation_iff _ _ _ _).mp (helicityDifference_native u v hx hy h)) t

/-- Exact attained endpoint range for the change of the native quadratic. -/
theorem helicityDifference_range (contrast t reading : ℝ) :
    (∃ (u v : Triple) (x y : ℝ → Strip), mass u v = 1 ∧ x 0 = hidden u ∧ y 0 = hidden v ∧
      IsNativeSolution contrast x y ∧ helicityDifference x y t = reading) ↔
      |reading| ≤ Real.sqrt 3 * |Real.sin (contrast * t / 4)| := by
  rw [← exchange_range]
  constructor
  · rintro ⟨u, v, x, y, hm, hx, hy, h, ht⟩
    have hg := (native_continuation_iff _ _ _ _).mp (helicityDifference_native u v hx hy h)
    exact ⟨u, v, hm, (congrFun hg t).symm.trans ht⟩
  · rintro ⟨u, v, hm, ht⟩
    obtain ⟨x, y, hx, hy, h⟩ := exists_native_solution contrast u v
    have hg := (native_continuation_iff _ _ _ _).mp (helicityDifference_native u v hx hy h)
    exact ⟨u, v, x, y, hm, hx, hy, h, (congrFun hg t).trans ht⟩

/-- Exact scalar minimax error for the physical endpoint difference on the
solenoidal, guide-restricted, energy-four checkpoint. -/
theorem helicityDifference_minimax (contrast t candidate tolerance : ℝ) :
    (∀ (u v : Triple) (x y : ℝ → Strip), mass u v = 1 → x 0 = hidden u → y 0 = hidden v →
      IsNativeSolution contrast x y → |helicityDifference x y t - candidate| ≤ tolerance) ↔
      Real.sqrt 3 * |Real.sin (contrast * t / 4)| + |candidate| ≤ tolerance := by
  rw [← native_minimax]
  constructor
  · intro bound u v X hm hX
    obtain ⟨x, y, hx, hy, h⟩ := exists_native_solution contrast u v
    have hg := (native_continuation_iff _ _ _ _).mp (helicityDifference_native u v hx hy h)
    rw [((native_continuation_iff _ _ _ _).mp hX).trans hg.symm]
    exact bound u v x y hm hx hy h
  · intro bound u v x y hm hx hy h
    exact bound u v _ hm (helicityDifference_native u v hx hy h)

end Native

/-- info: 'Mhd.HelicityContinuationMoments.form_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms form_identities

/-- info: 'Mhd.HelicityContinuationMoments.moment_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_range

/-- info: 'Mhd.HelicityContinuationMoments.minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimax

/-- info: 'Mhd.HelicityContinuationMoments.exchange_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exchange_range

/-- info: 'Mhd.HelicityContinuationMoments.initial_rate_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms initial_rate_alias

/-- info: 'Mhd.HelicityContinuationMoments.native_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_generator

/-- info: 'Mhd.HelicityContinuationMoments.native_initial_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_initial_rate

/-- info: 'Mhd.HelicityContinuationMoments.native_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_exchange

/-- info: 'Mhd.HelicityContinuationMoments.native_exchange_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_exchange_range

/-- info: 'Mhd.HelicityContinuationMoments.checkpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkpoint_iff

/-- info: 'Mhd.HelicityContinuationMoments.native_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_minimax

/-- info: 'Mhd.HelicityContinuationMoments.helicityDifference_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms helicityDifference_native

/-- info: 'Mhd.HelicityContinuationMoments.helicity_endpoints_eq_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms helicity_endpoints_eq_exchange

/-- info: 'Mhd.HelicityContinuationMoments.helicityDifference_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms helicityDifference_range

/-- info: 'Mhd.HelicityContinuationMoments.helicityDifference_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms helicityDifference_minimax

end

end Mhd.HelicityContinuationMoments
