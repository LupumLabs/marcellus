import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCubic

/-! # Connected regions with small relative force and determinant

Use the actual strengths at the observation time. Count arbitrary
spacetime witnesses one per connected region. Both time and position
may vary within the region. Equal spatial projections at
different times are allowed. Repeated traversals save one power of
precision in the resulting bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube

open Electrostatics Conditioned Packing.Charts Parabolic Set
open JointMixedTraverse JointWeakDeleteSpine JointMixedForm JointMixedDetector JointMixedPrism JointMixedTolerance
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {c : Chart Space} {T : Finset (ℝ × Space)} {L : ℕ}

def tube (p : Fin n → Space) (q Q : Fin n → ℝ) (δ : ℝ) : Set (ℝ × Space) :=
  {w | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2 ∈ near p (load q Q w.1) δ}

def region (p : Fin n → Space) (q Q : Fin n → ℝ) (L : ℕ) :=
  connectedComponentIn (tube p q Q ((2:ℝ)^L)⁻¹)

def inner (p : Fin n → Space) (q Q : Fin n → ℝ) (L : ℕ) :=
  tube p q Q (((2:ℝ)^L)⁻¹ / 1024)

def ActiveLine (q Q : Fin n → ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∃ i, load q Q t i ≠ 0

theorem detects (sign : Aligned q Q) (live : ActiveLine q Q) (L : ℕ) :
    JointMixedSandwich.Detects p (pull (turns L) (inner p q Q L))
      (pull (turns L) (tube p q Q ((2:ℝ)^L)⁻¹)) (JointMixedDetector.degree L + 2*2^turns L) := by
  apply detect (fun _ h => ⟨h.1,h.2.1.1⟩)
  intro c center
  have hb : 2^turns L ≤ 77*(L+55) := by have := allowed L; omega
  obtain ⟨R,deg,test⟩ := JointMixedDetector.test c p sign live center L hb
  refine ⟨R,1,by simpa using deg,fun a ha ht g b => ?_⟩
  obtain ⟨f,k⟩ := test a ha ht g b
  exact ⟨fun h => ⟨f h.2,by simp⟩,fun h => ⟨ht,k h.1⟩⟩

theorem nested (live : ActiveLine q Q) (L : ℕ) :
    inner p q Q L ⊆ tube p q Q ((2:ℝ)^L)⁻¹ := by
  rintro w ⟨ht,⟨off,force⟩,det⟩
  have low : (0:ℝ) < ((2:ℝ)^L)⁻¹/1024 := by positivity
  have le := div_le_self (by positivity : 0 ≤ ((2:ℝ)^L)⁻¹) (by norm_num : (1:ℝ) ≤ 1024)
  have pos : 0 ≤ scale p (load q Q w.1) w.2 :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans force.le) low
  exact ⟨ht,⟨off,force.trans_le (mul_le_mul_of_nonneg_right le pos)⟩,
    det.trans_le (mul_le_mul_of_nonneg_right le (pow_nonneg (slope_pos (live _ ht) off).le _))⟩

theorem separated :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      Aligned q Q → ActiveLine q Q → ∀ L : ℕ, ∀ T : Finset (ℝ × Space),
      (∀ w ∈ T, w ∈ inner p q Q L) →
      InjOn (region p q Q L) (T : Set (ℝ × Space)) →
      T.card ≤ C * n * (L+1)^3 := by
  obtain ⟨C,pay⟩ := cubic
  refine ⟨C*850000^4,?_⟩
  intro n _ p q Q sign live L T low sep
  exact pay (fun _ h => h.1) (fun _ h => h.1) (nested live L) (detects sign live L)
    (by unfold JointMixedDetector.degree; have := allowed L; omega) T low sep

/-- Even the entire collection of regions meeting the inner tube is finite. -/
theorem components :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      Aligned q Q → ActiveLine q Q → ∀ L : ℕ,
      (region p q Q L '' inner p q Q L).encard ≤ ((C * n * (L+1)^3 : ℕ) : ℕ∞) := by
  obtain ⟨C,count⟩ := separated
  refine ⟨C,?_⟩
  intro n _ p q Q sign live L
  by_contra! lt
  have next : ((C * n * (L+1)^3 + 1 : ℕ) : ℕ∞) ≤
      (region p q Q L '' inner p q Q L).encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr lt
  obtain ⟨S,sub,eq⟩ := exists_subset_encard_eq next
  obtain ⟨T,st,inj,im⟩ := SurjOn.exists_subset_injOn_image_eq sub
  rw [← im,inj.encard_image] at eq
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at eq
  have bound := count (p := p) sign live L fin.toFinset
    (fun _ hw => st (fin.mem_toFinset.mp hw)) (by simpa using inj)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube
