import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelMean
import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelInteger
import Max.Hypotheses.PolyMax.Challenge.Sheets.Roots

/-! # Common regular targets for every signing

The critical values of each fixed field are Haar-null. If the signed masses
are nonzero, the critical value sets are also compact. Thus an integer
maximizer has arbitrarily close targets in an open chamber where all
signings are simultaneously regular. A change of frame then returns to
the prescribed target over the reals.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelGeneric

open Electrostatics Level LevelRecord LevelPeak LevelMean Sheet Filter Topology MeasureTheory
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

/-- All actual inverse images are regular. This permits an empty fiber. -/
def Good (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) : Prop :=
  ∀ x, (∀ i, x ≠ p i) → field p q x = c → Regular p q c x

def All (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) : Prop :=
  ∀ s : Signs n, Good p (charges q s) c

theorem excludes :
    Good p q c ↔ c ∉ field p q '' {x | Discriminant.critical p q x} := by
  constructor
  · rintro h ⟨x,⟨off,zero⟩,eq⟩
    exact ((det_ne_iff_bijective _).mpr (h x off eq).bij) zero
  intro h x off eq
  exact ⟨off,eq,(det_ne_iff_bijective _).mp (fun bad => h ⟨x,⟨off,bad⟩,eq⟩)⟩

theorem regular_ae (p : Fin n → Space) (q : Fin n → ℝ) :
    ∀ᵐ c : Space ∂volume, Good p q c := by
  simp only [excludes]
  apply measure_eq_zero_iff_ae_notMem.mp
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ (field p q))
    volume (fun _ h => (hasStrictFDerivAt_field (q := q) h.1).hasFDerivAt.differentiableAt
      |>.hasFDerivAt.hasFDerivWithinAt) (fun _ h => h.2)

theorem cube_ae (p : Fin n → Space) (q : Fin n → ℝ) :
    ∀ᵐ c : Space ∂volume, All p q c :=
  ae_all_iff.mpr fun s => regular_ae p (charges q s)

theorem cube_dense (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) :
    ∃ᶠ d in 𝓝 c, All p q d :=
  mem_closure_iff_frequently.mp (Measure.dense_of_ae (cube_ae p q) c)

theorem good_open (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) : IsOpen {c | Good p q c} := by
  simp only [excludes]
  have cont : ContinuousOn (field p q) {x | Discriminant.critical p q x} :=
    fun _ h => (hasStrictFDerivAt_field h.1).continuousAt.continuousWithinAt
  exact ((Discriminant.critical_compact hp hq net).image_of_continuousOn cont).isClosed.isOpen_compl

theorem cube_open (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sums : Challenge.DistinctSums 1 q) : IsOpen {c | All p q c} := by
  unfold All
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun s => good_open hp
    (fun i => mul_ne_zero (polarity_ne _) (hq i)) (Challenge.Sheets.signed_mass hn sums s)

theorem exact (hp : Function.Injective p) (hc : c ≠ 0) (good : Good p q c) :
    ∃ z : Fin {x | Regular p q c x}.ncard → Space, Exact p q c z := by
  let T := {x | Regular p q c x}
  letI : Fintype T := (LevelEmbed.finite hp q hc).fintype
  let e := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard T)).symm
  refine ⟨Subtype.val ∘ e,⟨Subtype.val_injective.comp e.injective,fun j => (e j).property⟩,?_⟩
  intro x off val
  obtain ⟨j,eq⟩ := e.surjective ⟨x,good x off val⟩
  exact ⟨j,congrArg Subtype.val eq⟩

theorem arrays (hp : Function.Injective p) (hc : c ≠ 0) (good : All p q c) :
    ∀ s : Signs n, ∃ z : Fin (count p q c s) → Space, Exact p (charges q s) c z :=
  fun s => exact hp hc (good s)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelGeneric
