import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAssignment

/-! # Keep individual starts through a directional choice

After fixing the discarded region G, the same exceptional set works
for every finite sample from this array. On every remaining direction
one assignment per sample loses at most n + 2J starts. It continues
to work on all later restrictions, with the same height and positions.
The cost is the angular mass of the specified discarded region alone.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointUniversal

open Electrostatics Level RayChart RayCount RayEnd RayDirection RayZero RaySurface RayAngle
open RayAtlas RayPartition RayIntegral RayReached RayFoldDirections Set MeasureTheory
open JointAssignment

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {n m k J : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {c : Space} {R : ℝ} {E : Finset (Fin m)} {f : Fin m → Space} {a : Plane}

variable {G : Set Space}

def Serve (p : Fin n → Space) (q : Fin n → ℝ) (G : Set Space) (J : ℕ) (a : Plane) :=
  Good p q (dir a) ∧ ∀ m : ℕ, ∀ z : Fin m → Space, ∀ s : Sample p q 0 z,
    ∃ R, ∃ E : Finset (Fin m), ∃ f, m ≤ n + 2*J + E.card ∧ Match s (dir a) R E f ∧
      (∀ i ∈ E, f i ∉ G) ∧ ∀ V ⊆ E, V.card ≤ 2 * (V.image f).card

theorem deliver (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ha : a ∈ RayBudget.square) (ok : Good p q (dir a))
    (few : multiplicity p q (Domain p q ∩ G) a < (↑(J+1) : ℝ≥0∞)) :
    Serve p q G J a := by
  refine ⟨ok,?_⟩
  intro m z s
  have nz := RayAngle.live a
  obtain ⟨R,E,f,size,h⟩ := JointAssignment.initial hp hq s nz
  let U := E.filter fun i => f i ∈ G
  let V := E.filter fun i => f i ∉ G
  have sub : V ⊆ E := Finset.filter_subset ..
  have small : (U.image f).card < J+1 := by
    apply Nat.cast_lt (α := ℝ≥0∞) |>.mp
    apply lt_of_le_of_lt _ few
    apply dominates ha
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨he,hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hit,bear⟩ := (fiber s).mpr (h.actual i he)
    exact ⟨⟨hit.1,hg⟩,bear⟩
  have eq : U.card + V.card = E.card := Finset.card_filter_add_card_filter_not ..
  have cap := (h.restrict (show U ⊆ E from Finset.filter_subset ..)).capacity nz ok
  exact ⟨R,V,f,by omega,h.restrict sub,fun _ hi => (Finset.mem_filter.mp hi).2,
    fun W hw => (h.restrict (hw.trans sub)).capacity nz ok⟩

theorem exceptional (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (B : Atlas (Domain p q)) (mg : MeasurableSet G) (J : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square | ¬Serve p q G J a} ≤
      RaySpatial.mass p q B G := by
  have mt := (domain_measurable hp hq).inter mg
  have h := RayFoldDirections.measurable (trim B inter_subset_left mt) inter_subset_left
  rw [RaySpatial.apply B (Subset.refl _) mg]
  apply le_trans _ (mul_meas_ge_le_lintegral₀ h (↑(J+1) : ℝ≥0∞))
  apply mul_le_mul_right _ _
  apply measure_mono_ae
  filter_upwards [RayPanels.generic B] with a ok
  exact fun fail => le_of_not_gt fun few => fail.2 (deliver hp hq fail.1 ok few)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointUniversal
