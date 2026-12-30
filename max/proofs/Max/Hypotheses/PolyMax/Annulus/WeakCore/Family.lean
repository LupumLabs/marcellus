import Max.Hypotheses.PolyMax.Annulus.WeakCore.Compression
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Projection
import Max.Hypotheses.PolyMax.ComplexDegree.Counting

/-! # Small families of retained labels and reference fibers -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift Finset ComplexDegree
open scoped Classical

variable {n m : ℕ} {M : ℝ}

/-- Twelve perturbation labels and one test label can join the core. -/
def order (m : ℕ) := degree (m+13)

theorem order_pos (m : ℕ) : 0 < order m := by
  unfold order degree
  have : 0 < m+13-1 := by omega
  positivity

theorem degree_le_order (h : n ≤ m+13) : degree n ≤ order m := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  unfold order
  rw [degree_eq, degree_eq]
  gcongr
  norm_num

/-- Coefficient radius for the sign transport. -/
def radius (m : ℕ) (M : ℝ) := 1 / (M^16 * (M^128)^order m)

theorem radius_pos (m : ℕ) (pm : 0 < M) : 0 < radius m M := by
  unfold radius
  positivity

theorem compressed_radius (big : 8 ≤ M) (size : (n:ℝ) ≤ M) (m : ℕ) :
    3^12 * (n * (5 * radius m M)) ≤ 1 / (8 * (M^128)^order m) := by
  have pm : 0 < M := by linarith
  have slack : 40 * (3:ℝ)^12 ≤ M^15 :=
    (by norm_num : 40 * (3:ℝ)^12 ≤ 8^15).trans (by gcongr)
  have h := mul_le_mul slack size (by positivity) (by positivity)
  unfold radius
  field_simp
  linarith

def adjoin (T : Finset (Fin n)) (i : Fin n) (u : Fin 12 → Fin n) :=
  insert i (T ∪ univ.image u)

theorem adjoin_card (T : Finset (Fin n)) (i : Fin n) (u : Fin 12 → Fin n) :
    (adjoin T i u).card ≤ T.card + 13 := by
  have size : (univ.image u).card ≤ 12 := card_image_le.trans (by simp)
  unfold adjoin
  have union := card_union_le T (univ.image u)
  have insert_le := card_insert_le i (T ∪ univ.image u)
  omega

theorem covered (T : Finset (Fin n)) (i : Fin n) (A : Finset (Fin n))
    (size : A.card ≤ 12) : ∃ u, T ∪ A ⊆ adjoin T i u := by
  let u := Function.extend (Fin.castLE size) (labels A) (fun _ => i)
  refine ⟨u, (union_subset_union (Subset.refl T) ?_).trans (subset_insert _ _)⟩
  intro j hj
  obtain ⟨k,rfl⟩ := labels_hit hj
  exact mem_image.mpr ⟨_,mem_univ _,(Fin.castLE_injective size).extend_apply _ _ k⟩

theorem near_good (p : Fin n → Space) (c : Fin n → ℂ) {ε : ℝ} (pos : 0 < ε) :
    ∃ b ∈ (universal p).good, ∀ i, ‖b i - c i‖ ≤ ε := by
  obtain ⟨a,ha⟩ := (universal p).good_nonempty
  let u := fun t : ℂ => c + t • (a-c)
  have one : u 1 ∈ (universal p).good := by simpa [u]
  have good := Bounded.generic (h := universal p) one (line p c (a-c))
  have near : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, ‖u t i - c i‖ ≤ ε := by
    refine eventually_all.mpr fun i => ?_
    have cont : Continuous (fun t => ‖u t i - c i‖) := by unfold u; fun_prop
    exact (cont.continuousAt.eventually (gt_mem_nhds (by simpa [u] using pos))).mono
      fun _ h => le_of_lt h
  obtain ⟨t,ht,hb⟩ := ((good.filter_mono (nhdsNE_le_cofinite 0)).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u t,ht,hb⟩

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
