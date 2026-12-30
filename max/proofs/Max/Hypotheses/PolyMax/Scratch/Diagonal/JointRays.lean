import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCost

/-! # A single angular exception for all subfamilies of one named sample

Fix any measurable set of positions to discard. The subsample may
depend on the chosen direction. Even with that order of quantifiers,
one only pays for discarded positions reached by the full sample,
with their actual angular multiplicities.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRays

open Electrostatics Level RaySurface RayAngle RayAtlas RayPartition RayIntegral RayReached
open JointShelter RayCopyArea RayFoldDirections RayDirection Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal
open Challenge.Path (P)

variable {n m L J : ℕ} {R : Type*} {A : P (n+1)} {u : R → Space} {z : Fin m → Space}

variable {r : ℕ} {w : Fin r → Space} {G : Set Space} {a : Plane}

theorem inclusion (s : Sample A.1 A.2 0 z) (t : Sample A.1 A.2 0 w)
    (sub : range w ⊆ range z) : ends t ⊆ ends s := by
  intro x hx
  obtain ⟨atX,i,hi⟩ := (RayReached.iff t).mp hx
  obtain ⟨j,hj⟩ := sub (mem_range_self i)
  exact (RayReached.iff s).mpr ⟨atX,j,by rwa [hj]⟩

def All (_s : Sample A.1 A.2 0 z) (L J : ℕ) (G : Set Space) (a : Plane) :=
  Good A.1 A.2 (dir a) ∧
  ∀ r : ℕ, ∀ w : Fin r → Space, range w ⊆ range z →
    ∀ t : Sample A.1 A.2 0 w, ∃ E : Finset Space, r ≤ n + 2 * (E.card + J) ∧
      ∀ x ∈ E, Accessible (dir a) t x ∧ x ∈ common A.1 A.2 L ∧ x ∉ G

theorem one (hp : Function.Injective A.1) (hq : ∀ i, A.2 i ≠ 0)
    (safe : Guard L A u) (s : Sample A.1 A.2 0 z) (sel : range z ⊆ range u)
    (ha : a ∈ RayBudget.square) (ok : Good A.1 A.2 (dir a))
    (few : multiplicity A.1 A.2 (ends s ∩ G) a < (↑(J+1) : ℝ≥0∞)) :
    All s L J G a := by
  classical
  refine ⟨ok,?_⟩
  intro r w sub t
  have mem : dir a ∈ directions :=
    ⟨a,⟨Ioo_subset_Icc_self ha.1,Ioo_subset_Icc_self ha.2⟩,rfl⟩
  obtain ⟨E,cost,hit⟩ := JointReach.positions hp hq safe t (sub.trans sel) mem ok
  let T := E.filter fun x => x ∈ G
  let V := E.filter fun x => x ∉ G
  have small : T.card < J+1 := by
    apply Nat.cast_lt (α := ℝ≥0∞) |>.mp
    apply lt_of_le_of_lt _ few
    apply dominates ha
    intro x hx
    obtain ⟨he,hg⟩ := Finset.mem_filter.mp hx
    obtain ⟨old,bear⟩ := (fiber t).mpr (hit _ he).1
    exact ⟨⟨inclusion s t sub old,hg⟩,bear⟩
  have eq : T.card + V.card = E.card := Finset.card_filter_add_card_filter_not ..
  refine ⟨V,by omega,?_⟩
  intro x hx
  obtain ⟨he,hg⟩ := Finset.mem_filter.mp hx
  exact ⟨(hit x he).1,(hit x he).2,hg⟩

theorem exceptional (hp : Function.Injective A.1) (hq : ∀ i, A.2 i ≠ 0)
    (safe : Guard L A u) (s : Sample A.1 A.2 0 z) (sel : range z ⊆ range u)
    (B : Atlas (ends s)) (mg : MeasurableSet G) (J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square | ¬All s L J G a} ≤
      RaySpatial.mass A.1 A.2 B G := by
  obtain ⟨C⟩ := exists_atlas hp hq 0
  have mt := (RayReached.measurable hp hq s).inter mg
  have h := RayFoldDirections.measurable (trim B inter_subset_left mt)
    (inter_subset_left.trans (RayReached.sub s))
  rw [RaySpatial.apply B (RayReached.sub s) mg]
  apply le_trans _ (mul_meas_ge_le_lintegral₀ h (↑(J+1) : ℝ≥0∞))
  apply mul_le_mul_right _ _
  apply measure_mono_ae
  filter_upwards [RayPanels.generic C] with a ok
  exact fun fail => le_of_not_gt fun few => fail.2 (one hp hq safe s sel fail.1 ok few)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRays
