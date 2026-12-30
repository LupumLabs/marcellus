import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMinority

/-! # Fold regions of a physical directed merge

Use only actual singular points of the moving equilibrium surface
as witnesses. One mixed component can visit several regions, and
can fold repeatedly in the same region.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegions

open Electrostatics Set Conditioned JointWeakDeletePairs JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine
open JointMixedComponent JointMixedMinority JointMixedForm JointMixedTube
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Block := Set (ℝ × Space)

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {w : ℝ × Space} {T : Finset Space} {C U : Block}

theorem aligned (d : Directed q i j) : Aligned q (merge q i j) := by
  intro k
  by_cases hi : k = i
  · rw [hi,JointWeakDeleteMerge.zero _ d.ne]
    rcases le_total 0 (q i) with a|a
    · exact .inl ⟨a,le_rfl⟩
    · exact .inr ⟨a,le_rfl⟩
  by_cases hj : k = j
  · rw [hj,at_target _ d.ne]
    have h := d.le
    rcases le_total 0 (q j) with a|a
    · rw [abs_of_nonneg a] at h
      exact .inl ⟨a,by linarith [neg_le_abs (q i)]⟩
    · rw [abs_of_nonpos a] at h
      exact .inr ⟨a,by linarith [le_abs_self (q i)]⟩
  rw [unchanged q hi hj]
  exact (le_total 0 (q k)).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)

theorem active (nz : q i ≠ 0) (ne : i ≠ j) : ActiveLine q (merge q i j) := by
  intro t ht
  refine ⟨i,?_⟩
  have eq : load q (merge q i j) t i = (1-t) * q i := by
    simp only [load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      JointWeakDeleteMerge.zero _ ne]
    ring
  rw [eq]
  exact mul_ne_zero (sub_pos.mpr ht.2).ne' nz

variable [NeZero n]

theorem inside (live : ActiveLine q Q) (h : w ∈ singular p q Q) {δ : ℝ}
    (pos : 0 < δ) : w ∈ tube p q Q δ := by
  obtain ⟨ht,⟨off,eq⟩,det⟩ := h
  have hs := slope_pos (live _ ht) off
  refine ⟨ht,⟨off,?_⟩,?_⟩
  · rw [eq,norm_zero,scale_eq]
    refine mul_pos pos (mul_pos ?_ hs)
    obtain ⟨k,_,kmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun k => dist w.2 (p k)
    rw [kmin]
    exact dist_pos.mpr (off _)
  · unfold jac at det
    rw [det,abs_zero]
    exact mul_pos pos (pow_pos hs 3)

def zone (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) :=
  region p q (merge q i j) L

def Visits (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (C U : Block) :=
  ∃ w ∈ C, w ∈ singular p q (merge q i j) ∧ zone p q i j L w = U

theorem visits (r : Ready p q) (d : Directed q i j) (L : ℕ)
    (hc : C ∈ mixed p q i j T) : ∃ U, Visits p q i j L C U := by
  obtain ⟨u,hu,s,_⟩ := fold r d hc
  exact ⟨_,u,hu,s,rfl⟩

/-- A finite list of all regions reached at exact folds. -/
theorem inventory :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      q i ≠ 0 → Directed q i j → ∀ L : ℕ, ∃ A : Finset Block,
        A.card ≤ K * n * (L+1)^3 ∧
        ∀ U, U ∈ A ↔ ∃ w ∈ singular p q (merge q i j), zone p q i j L w = U := by
  obtain ⟨K,cost⟩ := JointMixedTube.components
  refine ⟨K,?_⟩
  intro n _ p q i j nz d L
  let S := zone p q i j L '' singular p q (merge q i j)
  have sub : S ⊆ region p q (merge q i j) L '' inner p q (merge q i j) L :=
    image_mono (fun _ h => inside (active nz d.ne) h (by positivity))
  have bound := (encard_le_encard sub).trans (cost (aligned d) (active nz d.ne) L)
  have fin : S.Finite := finite_of_encard_le_coe bound
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_le] at bound
  exact ⟨fin.toFinset,bound,fun _ => fin.mem_toFinset⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegions
