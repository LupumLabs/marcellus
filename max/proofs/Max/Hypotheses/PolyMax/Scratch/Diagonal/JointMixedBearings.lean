import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount

/-! # The weight of a root equals the area of its surviving bearings

For a single original root there is at most one terminal on an ordinary
bearing. On the exceptional null set we make no uniqueness claim.
The image set is measurable in the completion of angular volume.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBearings

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x : Space} {a : Plane}

def seen (s : Sample p q 0 z) (τ : ℝ) (x : Space) :=
  {a ∈ RayBudget.square | ∃ y ∈ trace p q (remaining s τ) x, bearing p q y = a}

def value (s : Sample p q 0 z) (τ : ℝ) (x : Space) (a : Plane) :=
  number (trace p q (remaining s τ) x) (bearing p q) a * RayBudget.window a

theorem present (s : Sample p q 0 z) (τ : ℝ) (x : Space) (a : Plane) :
    a ∈ seen s τ x ↔ 0 < value s τ x a := by
  by_cases ok : a ∈ RayBudget.square
  · rw [value,RayBudget.window,indicator_of_mem ok,Pi.one_apply,mul_one]
    let S := trace p q (remaining s τ) x ∩ bearing p q ⁻¹' {a}
    have eq : a ∈ seen s τ x ↔ S.Nonempty :=
      ⟨fun h => by obtain ⟨y,hy,eq⟩ := h.2; exact ⟨y,hy,eq⟩,
        fun ⟨y,hy,eq⟩ => ⟨ok,y,hy,eq⟩⟩
    rw [eq]
    change S.Nonempty ↔ 0 < (S.encard : ℝ≥0∞)
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he]
      simp
    have high := ENat.toENNReal_mono (one_le_encard_iff_nonempty.mpr he)
    rw [ENat.toENNReal_one] at high
    exact iff_of_true he (zero_lt_one.trans_le high)
  simp [value,RayBudget.window,seen,ok]

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (hx : x ∈ rows s) :
    NullMeasurableSet (seen s τ x) volume := by
  obtain ⟨A⟩ := JointMixedOverlap.atlas hp hq s τ
  let S := trace p q (remaining s τ) x
  have sub : S ⊆ remaining s τ := fun _ h => h.1
  have dom := (sub.trans (JointMixedOverlap.subset s τ)).trans (RayReached.sub s)
  let B := trim A sub (JointMixedRoot.measured s (JointMixedOverlap.measured hp hq s τ) hx)
  have ae : AEMeasurable (value s τ x) volume := by
    change AEMeasurable (fun a => number S (bearing p q) a * RayBudget.window a) volume
    simp_rw [RayIntegral.count B,← ENNReal.tsum_mul_right]
    exact AEMeasurable.tsum fun i => RayArea.measurable (B.image i)
      (smooth B (differentiable dom) i) RayBudget.measurable
  rw [show seen s τ x = {a | 0 < value s τ x a} from Set.ext (present s τ x)]
  exact nullMeasurableSet_lt aemeasurable_const ae

theorem ordinary (s : Sample p q 0 z) (τ : ℝ) (hx : x ∈ rows s)
    (good : Good p q (dir a)) :
    value s τ x a = (seen s τ x).indicator 1 a := by
  by_cases ha : a ∈ seen s τ x
  · rw [indicator_of_mem ha,Pi.one_apply]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [value,RayBudget.window,indicator_of_mem ha.1,Pi.one_apply,mul_one]
    let S := trace p q (remaining s τ) (z i) ∩ bearing p q ⁻¹' {a}
    have sub : S.Subsingleton := by
      rintro y ⟨⟨my,ay⟩,ey⟩ w ⟨⟨mw,aw⟩,ew⟩
      have dy := RayReached.sub s (JointMixedOverlap.subset s τ my)
      have dw := RayReached.sub s (JointMixedOverlap.subset s τ mw)
      have tr := good y (RayAngle.position.mpr ⟨dy,ey⟩)
      exact RayFinite.same (RayAngle.live a) tr dy.2 dw.2
        (JointTailNamed.hit s dy ey (j := i) ay) (JointTailNamed.hit s dw ew (j := i) aw)
    obtain ⟨y,hy,eq⟩ := ha.2
    have card : S.encard = 1 := le_antisymm (encard_le_one_iff_subsingleton.mpr sub)
      (one_le_encard_iff_nonempty.mpr ⟨y,hy,eq⟩)
    change (S.encard : ℝ≥0∞) = 1
    simp [card]
  rw [indicator_of_notMem ha]
  exact nonpos_iff_eq_zero.mp (not_lt.mp (mt (present s τ x a).mpr ha))

theorem area (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (hx : x ∈ rows s) :
    JointMixedRoot.weight s τ x = volume (seen s τ x) := by
  obtain ⟨B⟩ := RayAtlas.exists_atlas hp hq 0
  rw [← lintegral_indicator_one₀ (measured hp hq s τ hx)]
  exact lintegral_congr_ae ((RayPanels.generic B).mono fun _ => ordinary s τ hx)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBearings
