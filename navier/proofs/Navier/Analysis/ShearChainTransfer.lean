import Navier.Analysis.ShearChainEnvelope
import Navier.Analysis.ShearChainFrame
import Navier.Analysis.ShearChainPeak
import Navier.Analysis.ShearChainReturn

/-!
# From localized shear rows to a peak certificate

The only finite probes are for the exact compressed evolution. Any slab
defect, rounding and join error must already be paid for at those probes.
The evolution identities and the late envelope are separate analytic inputs.
-/

namespace Navier.Shear.Chain

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A slab for a true or reverse trajectory. The cap applies to every block.
The reverse trial can start with nonzero exterior blocks. -/
structure Slab (u : ℤ → ℝ → E) (T M : ℝ) : Prop where
  continuous : ∀ n, ContinuousOn (u n) (Icc 0 T)
  bound : ∀ n, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M
  initial : ∀ n : ℤ, 6 ≤ n.natAbs → ‖u n 0‖ ≤ M * shell n.natAbs
  links : ∀ n : ℤ, 6 ≤ n.natAbs → ∀ t ∈ Ioc 0 T, ∃ f : E,
    HasDerivWithinAt (u n) (f - ((n : ℝ)^2 + 2) • u n t) (Icc 0 T) t ∧
    ‖f‖ ≤ 20 * (‖u (n - 1) t‖ + ‖u (n + 1) t‖)

theorem Slab.profile {u : ℤ → ℝ → E} {T M : ℝ} (h : Slab u T M) (ht : 0 ≤ T) :
    ∀ n : ℤ, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ M * shell n.natAbs :=
  shell_orbit ht ((norm_nonneg _).trans (h.bound 0 0 ⟨le_rfl, ht⟩))
    h.continuous h.bound (fun n _ => h.bound n) h.initial h.links

/-- The two exterior traces start one site farther out than the trial.
The link norm is charged only on the trial side of the pairing. -/
theorem Row.localized_of_slabs {P : Ports H E} {x : Row H E} {N : ℕ} {t a : ℝ}
    {u v : ℤ → ℝ → E} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (full : Slab u t (35 * a)) (trial : Slab v t (35^2 * a))
    (hi : IntegrableOn (x.impulse P t) (Ioc 0 t))
    (outer : ∀ s ∈ Icc 0 t, ∀ k : ℕ, x.neg s k = u (-(↑(N+1+k) : ℤ)) s ∧
      x.pos s k = u (↑(N+1+k)) s)
    (links : ∀ s ∈ Icc 0 t, ‖P.left s x.retained‖ ≤ 20 * ‖v (-(N : ℤ)) s‖ ∧
      ‖P.right s x.retained‖ ≤ 20 * ‖v N s‖) :
    x.Localized P N t a := by
  refine ⟨ha, hi, ?_, ?_⟩
  · intro s hs k
    rw [(outer s hs k).1, (outer s hs k).2]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using And.intro (full.profile ht (-(↑(N+1+k) : ℤ)) s hs)
      (full.profile ht (↑(N+1+k)) s hs)
  · intro s hs
    obtain ⟨l,r⟩ := links s hs
    rw [mul_assoc 20, mul_assoc 20]
    constructor
    · exact l.trans (mul_le_mul_of_nonneg_left (by simpa using trial.profile ht (-N : ℤ) s hs)
        (by norm_num))
    · exact r.trans (mul_le_mul_of_nonneg_left (by simpa using trial.profile ht N s hs)
        (by norm_num))

/-- Real caps at three right endpoints. -/
structure SpatialCaps : Prop where
  probe : spatial 20 0.130126079520 < 834 / 10^15
  localCell : spatial 20 0.14 < 952 / 10^15
  horizon : spatial 20 4 < 639 / 10^12

structure Jet (H E : Type*) where
  value : Row H E
  first : Row H E
  second : Row H E

namespace Jet

variable (x : Jet H E)

def gain := ‖x.value.retained‖^2
def slope := 2 * ⟪x.value.retained, x.first.retained⟫_ℝ
def curvature := 2 * (‖x.first.retained‖^2 + ⟪x.value.retained, x.second.retained⟫_ℝ)

def firstSq : ℝ :=
  ∑ n ∈ ({0,1,2} : Finset ℤ), dualGram n (dual 24 sensor n) (dual 24 sensor n)

def secondSq : ℝ :=
  ∑ n ∈ ({-1,0,1,2,3} : Finset ℤ),
    dualGram n (dual 24 (dual 24 sensor) n) (dual 24 (dual 24 sensor) n)

/-- The identities refer to the infinite gain after splitting and Duhamel.
They do not differentiate an energy-norm error. -/
structure Models (P : Ports H E) (G : ℝ → ℝ) (t : ℝ) : Prop where
  zero : x.value.Localized P 20 t 1
  one : x.first.Localized P 20 t (√firstSq)
  two : x.second.Localized P 20 t (√secondSq)
  value_eq : G t = x.value.pairing P x.value t
  first_eq : deriv G t = 2 * x.value.pairing P x.first t
  second_eq : deriv (deriv G) t =
    2 * (x.first.pairing P x.first t + x.value.pairing P x.second t)

variable {x} {P : Ports H E} {G : ℝ → ℝ} {t : ℝ} [CompleteSpace H]

theorem Models.errors (h : x.Models P G t) (ht : 0 ≤ t) :
    |G t - x.gain| ≤ spatial 20 t ∧
    |deriv G t - x.slope| ≤ 40 * spatial 20 t ∧
    |deriv (deriv G) t - x.curvature| ≤ 1576 * spatial 20 t := by
  have cut : 5 ≤ (20 : ℕ) := by decide
  have v := Row.return_le cut ht h.zero h.zero
  have d₁ := Row.return_le cut ht h.zero h.one
  have d₂ := Row.return_le cut ht h.zero h.two
  have sq := Row.return_le cut ht h.one h.one
  have f : firstSq = 377 := seed_one_sq _ (Finset.Subset.refl _)
  have s : secondSq = 1851755/11 := seed_two_sq _ (Finset.Subset.refl _)
  simp only [real_inner_self_eq_norm_sq, one_mul, f, s, Real.mul_self_sqrt (by norm_num :
    (0 : ℝ) ≤ 377)] at v d₁ d₂ sq
  have pos := (abs_nonneg _).trans v
  have b₁ : √(377 : ℝ) ≤ 20 := (Real.sqrt_le_iff).mpr (by norm_num)
  have b₂ : √((1851755 : ℝ)/11) ≤ 411 := (Real.sqrt_le_iff).mpr (by norm_num)
  rw [h.value_eq, h.first_eq, h.second_eq, gain, slope, curvature]
  refine ⟨v, ?_, ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [d₁, mul_le_mul_of_nonneg_right b₁ pos]
  · rw [← mul_sub, add_sub_add_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e := (abs_add_le _ _).trans (add_le_add sq d₂)
    linarith only [e, mul_le_mul_of_nonneg_right b₂ pos]

end Jet

/-- These margins concern compressed rows, before adding spatial error. -/
structure FiniteChecks (j : ℝ → Jet H E) : Prop where
  midpoint : (j 0.130126079515).gain ∈ Icc 1.153338591372708 1.153338591372710
  left : 3.7e-10 < (j 0.130126079510).slope
  right : (j 0.130126079520).slope < -3.7e-10
  localCell : ∀ t ∈ Icc (0.12 : ℝ) 0.14,
    (j t).curvature ∈ Icc (-109.999999998) (-60.000000002)
  outside : ∀ t ∈ Icc (0 : ℝ) 4, t ∉ Icc (0.12 : ℝ) 0.14 → (j t).gain < 1.15199

structure Evolution (P : Ports H E) (j : ℝ → Jet H E) (G : ℝ → ℝ) : Prop where
  rows : ∀ t ∈ Icc (0 : ℝ) 4, (j t).Models P G t
  smooth : ∀ t ∈ Icc (0.12 : ℝ) 0.14, DifferentiableAt ℝ G t
  smooth' : ∀ t ∈ Icc (0.12 : ℝ) 0.14, DifferentiableAt ℝ (deriv G) t
  late : ∀ t ≥ (4 : ℝ), G t ≤ sensorEnvelope t

theorem enclosures [CompleteSpace H] {P : Ports H E} {j : ℝ → Jet H E} {G : ℝ → ℝ}
    (ev : Evolution P j G) (finite : FiniteChecks j) (caps : SpatialCaps) :
    PeakEnclosures G := by
  have probe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 0.130126079520) :=
    (spatial_mono 20 ht.1 ht.2).trans_lt caps.probe
  refine ⟨ev.smooth, ev.smooth', ?_, ?_, ?_, ?_, ?_, fun t ht => (ev.late t ht).trans_lt (sensor_late ht)⟩
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 4 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨lo, hi⟩ := abs_le.mp ((ev.rows t ht').errors ht'.1).2.2
    have err := (spatial_mono 20 ht'.1 ht.2).trans_lt caps.localCell
    obtain ⟨l, r⟩ := finite.localCell t ht
    constructor <;> linarith only [lo, hi, l, r, err]
  · have e := (abs_le.mp ((ev.rows 0.130126079510 (by norm_num)).errors (by norm_num)).2.1).1
    linarith only [finite.left, e, probe 0.130126079510 (by norm_num)]
  · have e := (abs_le.mp ((ev.rows 0.130126079520 (by norm_num)).errors (by norm_num)).2.1).2
    linarith only [finite.right, e, caps.probe]
  · obtain ⟨lo, hi⟩ := abs_le.mp ((ev.rows 0.130126079515 (by norm_num)).errors (by norm_num)).1
    constructor <;> linarith only [finite.midpoint.1, finite.midpoint.2, lo, hi,
      probe 0.130126079515 (by norm_num)]
  · intro t ht far
    have e := (abs_le.mp ((ev.rows t ht).errors ht.1).1).2
    linarith only [e, finite.outside t ht far, (spatial_mono 20 ht.1 ht.2).trans_lt caps.horizon]

end
end Navier.Shear.Chain

/-- info: 'Navier.Shear.Chain.Row.localized_of_slabs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.Row.localized_of_slabs

/-- info: 'Navier.Shear.Chain.Jet.Models.errors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.Jet.Models.errors

/-- info: 'Navier.Shear.Chain.enclosures' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.enclosures
