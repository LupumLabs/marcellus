import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointShelter

/-! # Reaching the unpaid region from a chosen subset of the reversal starts

The sample here may be far smaller than the whole unbiased fiber.
The incidence count uses only components with their starting point
in this sample. The angular mass below counts their actual reached
positions with multiplicity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointReach

open Electrostatics Level Set MeasureTheory JointShelter RaySurface RayAtlas
open RayCopyCount RayCopyReady RayCopyArea RayDirection RayAngle RayPanels RayReached
open RayPartition RayIntegral RayBudget RayZero RayEnd

set_option autoImplicit false
noncomputable section

open scoped ENNReal
open Challenge.Path (P)

variable {n m L : ℕ} {R : Type*} {A : P (n+1)} {u : R → Space} {z : Fin m → Space}

theorem positions (hp : Function.Injective A.1) (hq : ∀ i, A.2 i ≠ 0)
    (safe : Guard L A u) (s : Sample A.1 A.2 0 z) (sel : range z ⊆ range u)
    {d : Space} (hd : d ∈ directions) (ok : Good A.1 A.2 d) :
    ∃ E : Finset Space, m ≤ n + 2 * E.card ∧
      ∀ x ∈ E, Accessible d s x ∧ x ∈ common A.1 A.2 L := by
  obtain ⟨t,pos,K,cp,stock,miss⟩ := safe _ _ sel d hd
  have nz := RayCopyArea.live _ hd
  have stay := RayCopyTrap.ray nz pos cp s stock.safe
  have count := incidence hp hq (line nz pos).cont (RayDirection.live nz pos)
    (sample d t s) stay (k := n) (by rw [final]; exact stock.last)
  obtain ⟨E,le,hit⟩ := distinct nz pos s stay stock.last ok
  refine ⟨E,count.trans (Nat.add_le_add_left le _),?_⟩
  intro x hx
  exact ⟨(hit x hx).2,fun k hk b C => miss k hk b C (hit x hx).1⟩

theorem raw (hp : Function.Injective A.1) (hq : ∀ i, A.2 i ≠ 0)
    (safe : Guard L A u) (s : Sample A.1 A.2 0 z) (sel : range z ⊆ range u)
    (B : Atlas (ends s)) :
    (m : ℝ≥0∞) ≤ n + 2 * RaySpatial.mass A.1 A.2 B (common A.1 A.2 L) := by
  obtain ⟨C⟩ := exists_atlas hp hq 0
  let S := ends s ∩ common A.1 A.2 L
  have b : (∫⁻ a, (m : ℝ≥0∞) * window a) ≤
      ∫⁻ a, (n : ℝ≥0∞) * window a + 2 * (number S (bearing A.1 A.2) a * window a) := by
    apply lintegral_mono_ae
    filter_upwards [generic C] with a good
    by_cases ha : a ∈ square
    · have mem : dir a ∈ directions :=
        ⟨a,⟨Ioo_subset_Icc_self ha.1,Ioo_subset_Icc_self ha.2⟩,rfl⟩
      obtain ⟨E,le,hit⟩ := positions hp hq safe s sel mem good
      have sub : (E : Set Space) ⊆ S ∩ bearing A.1 A.2 ⁻¹' {a} := by
        intro x hx
        obtain ⟨pos,out⟩ := hit _ hx
        obtain ⟨atX,bear⟩ := (RayReached.fiber s).mpr pos
        exact ⟨⟨atX,out⟩,bear⟩
      have low : (E.card : ℝ≥0∞) ≤ number S (bearing A.1 A.2) a := by
        simpa [number] using ENat.toENNReal_mono (encard_mono sub)
      have enough : (m : ℝ≥0∞) ≤ n + 2 * number S (bearing A.1 A.2) a :=
        le_trans (by exact_mod_cast le) (add_le_add le_rfl (mul_le_mul_right low 2))
      simpa only [add_mul,mul_assoc] using mul_le_mul_left enough (window a)
    simp [window,ha]
  rw [lintegral_add_left (measurable_const.mul RayBudget.measurable),
    lintegral_const_mul _ RayBudget.measurable,lintegral_const_mul _ RayBudget.measurable,
    lintegral_const_mul' 2 _ (by simp),unit,mul_one,mul_one] at b
  rwa [RaySpatial.apply B (RayReached.sub s) (RayCopyArea.closed ..).measurableSet]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointReach
