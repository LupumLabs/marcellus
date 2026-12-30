import Max.Hypotheses.PolyMax.Projective.Marked.Bound
import Max.Hypotheses.PolyMax.Projective.Marked.Lower
import Max.Hypotheses.PolyMax.Projective.Sharp.Split

/-! # The sharp common-root bound with the last two rows omitted -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ}
  {U : Set (Fin a → ℂ)} {u : ℂ}

private theorem exhaust (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (i : Fin a) (S : Finset (Fin a → ℂ))
    (size : a.factorial * (budget c).choose a ≤ S.card)
    (ok : ∀ y ∈ S, Eligible U y ∧ system (offsets t) c (exponents i α) y = 0) :
    (contacts t c α a).encard = (a * (budget c).choose a : ℕ) ∧
      ∀ p ∈ contacts t c α a, ∃ y, Eligible U y ∧ point (t 0) i y = p := by
  let T := S.image (point (t 0) i)
  have sub : (↑T : Set (ℝ[X] × ℂ)) ⊆ contacts t c α a := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
    exact point_mem (ok y hy).1.2.1 (ok y hy).1.2.2 (ok y hy).2
  have low : ((a * (budget c).choose a : ℕ) : ℕ∞) ≤ (↑T : Set (ℝ[X] × ℂ)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    apply ENat.coe_le_coe.mpr
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos a)
    have h := lower (t 0) i S (fun _ hy => (ok _ hy).1.2)
    exact le_trans (by rw [mul_comm a, mul_right_comm, mul_comm _ a.factorial]
                       exact Nat.mul_le_mul_right a size) h
  have high := bound ht nz ha a
  refine ⟨le_antisymm high (low.trans (Set.encard_le_encard sub)),?_⟩
  have all := T.finite_toSet.eq_of_subset_of_encard_le sub (high.trans low)
  intro p hp
  rw [← all] at hp
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hp
  exact ⟨y,(ok y hy).1,eq⟩

/-- Choose the slot to mark. With two missing rows, the shared upper
roots alone can exhaust the bound inside any prescribed neighborhood. -/
theorem sharp_near (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (hu : 0 < u.im) (op : IsOpen U) (near : (fun _ => u) ∈ U) (i : Fin a) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧
      ∀ᶠ w in 𝓝 v, (∀ j, 0 < c j * w j) ∧
        (contacts t w α a).encard = (a * (budget c).choose a : ℕ) ∧
        ∀ p ∈ contacts t w α a, ∃ y, Eligible U y ∧ point (t 0) i y = p := by
  obtain ⟨v,same,S,size,ok⟩ := attain ht nz hu (op.mem_nhds near) (nonneg ha i)
  refine ⟨v,same,?_⟩
  let f := fun w : Fin (n+1) → ℝ => (offsets t,w,exponents i α)
  have cont : Continuous f := by unfold f; fun_prop
  have live := (cont.continuousAt (x := v)).eventually (persist_sample op S ok)
  filter_upwards [signs_near same,live] with w hw h
  obtain ⟨T,num,hit⟩ := h
  refine ⟨hw,?_⟩
  rw [same_budget hw]
  exact exhaust ht (fun j => right_ne_zero_of_mul (hw j).ne') ha i T
    (by rw [num,← same_budget hw]; exact size) (fun y hy => ⟨(hit y hy).1,(hit y hy).2.1⟩)

theorem sharp (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧
      (contacts t v α a).encard = (a * (budget c).choose a : ℕ) := by
  by_cases pos : 0 < a
  · obtain ⟨v,same,live⟩ := sharp_near ht nz ha (u := Complex.I) (by simp)
      (U := Set.univ (α := Fin a → ℂ)) isOpen_univ (Set.mem_univ _) ⟨0,pos⟩
    exact ⟨v,same,live.self_of_nhds.2.1⟩
  exact ⟨c,fun j => mul_self_pos.mpr (nz j),le_antisymm (bound ht nz ha a)
    (by simp [show a = 0 by omega])⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
