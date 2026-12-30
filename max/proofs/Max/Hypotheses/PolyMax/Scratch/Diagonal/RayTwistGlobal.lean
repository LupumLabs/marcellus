import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistTail
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDirections

/-! # One tail for every selected sample of an array

The complete regular locus is finite even if other equilibria are
singular. Its reached set controls the multiplicities of every
subfamily, including those chosen after seeing a bias direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGlobal

open Electrostatics Challenge Level RayAtlas RaySurface RayReached RayTwistTail
open Set MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

theorem inventory (p : Fin n → Space) (q : Fin n → ℝ) :
    ∃ m : ℕ, ∃ z : Fin m → Space, ∃ s : Sample p q 0 z,
      ∀ j : ℕ, ∀ y : Fin j → Space, ∀ t : Sample p q 0 y, ends t ⊆ ends s := by
  let T := nondegenerateEquilibria q p
  have fin : T.Finite := (isolated_equilibria_finite p q).1.subset
    (le_isolated T (Subset.refl T))
  letI : Fintype T := fin.fintype
  let e := (Fintype.equivFin T).symm
  let s : Sample p q 0 (Subtype.val ∘ e) :=
    ⟨Subtype.val_injective.comp e.injective,fun i =>
      zero_iff.mpr (mem_nondegenerate_iff.mp (e i).property)⟩
  refine ⟨_,_,s,?_⟩
  intro j y t x hx
  obtain ⟨atX,i,hi⟩ := (RayReached.iff t).mp hx
  have mem : y i ∈ T := mem_nondegenerate_iff.mpr (zero_iff.mp (t.reg i))
  obtain ⟨k,eq⟩ := e.surjective ⟨y i,mem⟩
  exact (RayReached.iff s).mpr ⟨atX,k,by simpa only [Function.comp_apply,eq] using hi⟩

variable [NeZero n]

def remainder (p : Fin n → Space) (q : Fin n → ℝ) (b L : ℕ) (ε : ℝ≥0∞) :=
  ∀ j : ℕ, ∀ y : Fin j → Space, ∀ t : Sample p q 0 y, ∀ A : Atlas (ends t),
    RaySpatial.mass p q A (missed p q b L) < ε

def missedDirections (p : Fin n → Space) (q : Fin n → ℝ) (b L : ℕ) :=
  {a ∈ RayBudget.square | ∃ j : ℕ, ∃ y : Fin j → Space, ∃ t : Sample p q 0 y,
    ∃ x, RayDirection.Accessible (RayAngle.dir a) t x ∧ x ∈ missed p q b L}

theorem directions {ε : ℝ≥0∞} {b L : ℕ} (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : remainder p q b L ε) : volume (missedDirections p q b L) < ε := by
  obtain ⟨_,_,s,big⟩ := inventory p q
  obtain ⟨A⟩ := charts hp hq 0 s
  have paid := h _ _ s A
  have mt := RayTwistTail.measurable p q b L
  have mc := (RayReached.measurable hp hq s).inter mt
  have meas := RayFoldDirections.measurable (RayIntegral.trim A inter_subset_left mc)
    (inter_subset_left.trans (sub s))
  rw [RaySpatial.apply A (sub s) mt] at paid
  have bd := mul_meas_ge_le_lintegral₀ meas 1
  rw [one_mul] at bd
  refine lt_of_le_of_lt (measure_mono ?_) (bd.trans_lt paid)
  rintro a ⟨ha,j,y,t,x,acc,late⟩
  obtain ⟨mem,bear⟩ := (fiber t).mpr acc
  simpa using RayFoldDirections.dominates (p := p) (q := q) (S := ends s ∩ missed p q b L)
    ha {x} (by simpa using And.intro (And.intro (big j y t mem) late) bear)

theorem small (good : RayTwistGeneric.Regular (p,q)) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (b : ℕ) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∀ᶠ L in atTop, remainder p q b L ε := by
  obtain ⟨_,_,s,big⟩ := inventory p q
  obtain ⟨A⟩ := charts hp hq 0 s
  filter_upwards [(limit good hp hq s A b).eventually (gt_mem_nhds pos)]
    with L low j y t B
  apply lt_of_le_of_lt _ low
  rw [RaySpatial.apply B (sub t) (RayTwistTail.measurable ..),
    RaySpatial.apply A (sub s) (RayTwistTail.measurable ..)]
  exact RayApart.mono p q (inter_subset_inter_left _ (big j y t))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGlobal
