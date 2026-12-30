import Max.Hypotheses.PolyMax.Packing.Charts
import Max.Hypotheses.PolyMax.Conditioned.Components.Patch
import Max.Hypotheses.PolyMax.Conditioned.Patches

/-! # A linear bound on the number of occupied small-field components

The estimate also counts components reached by approximate solutions.
No isolation, simplicity, or control of the other roots is required.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Set

set_option autoImplicit false
noncomputable section

/-- Count a finite list with one witness in each distinct component. -/
theorem separated_count :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ},
      (∃ i, q i ≠ 0) → ∀ L : ℕ, ((2 : ℝ)^L)⁻¹ ≤ τ → ∀ T : Finset Space,
      (∀ x ∈ T, x ∈ core p q τ) →
      InjOn (connectedComponentIn (smallField p q τ)) (T : Set Space) →
      T.card ≤ C * n * (L+1)^3 := by
  classical
  obtain ⟨M,patch⟩ := patches
  refine ⟨31*M*44376^3,?_⟩
  intro n _ p q τ active L fine T low sep
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  calc
    T.card ≤ 31 * n * (M * (degree L + 4)^3) := by
      apply count_sites hn p (fun x hx => (low x hx).1)
      intro c U sub fit
      rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp
      obtain ⟨_,h⟩ := fit x hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h.center
      obtain ⟨A,size,cover,good⟩ := patch p c U fit
      let W (u : Patch) := U.filter (· ∈ u.region c)
      have inc : U ⊆ A.biUnion W := by
        intro y hy
        obtain ⟨u,hu,hy'⟩ := cover _ hy
        exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hy,hy'⟩⟩
      have each (u : Patch) (hu : u ∈ A) : (W u).card ≤ (degree L + 4)^3 := by
        have st : W u ⊆ T := (Finset.filter_subset _ U).trans sub
        exact u.count_core ⟨i,hi⟩ active L fine (good u hu)
          (fun _ hy => (Finset.mem_filter.mp hy).2) (fun _ hy => low _ (st hy))
          (sep.mono st)
      have bound := (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum each))
      rw [Finset.sum_const,smul_eq_mul] at bound
      exact bound.trans (Nat.mul_le_mul_right _ size)
    _ ≤ 31*n * (M * (44376 * (L+1))^3) := by
      have le : degree L + 4 ≤ 44376 * (L+1) := by unfold degree; omega
      gcongr
    _ = _ := by ring

/-- Count components themselves, including when the low-field core is infinite. -/
theorem component_encard :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ},
      (∃ i, q i ≠ 0) → ∀ L : ℕ, ((2 : ℝ)^L)⁻¹ ≤ τ →
      (connectedComponentIn (smallField p q τ) '' core p q τ).encard ≤
        ((C * n * (L+1)^3 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨C,count⟩ := separated_count
  refine ⟨C,?_⟩
  intro n _ p q τ active L fine
  by_contra! lt
  have next : ((C * n * (L+1)^3 + 1 : ℕ) : ℕ∞) ≤
      (connectedComponentIn (smallField p q τ) '' core p q τ).encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr lt
  obtain ⟨S,sub,eq⟩ := exists_subset_encard_eq next
  obtain ⟨T,st,inj,im⟩ := SurjOn.exists_subset_injOn_image_eq sub
  rw [← im,inj.encard_image] at eq
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card, Nat.cast_inj] at eq
  have bound := count (p := p) active L fine fin.toFinset
    (fun _ hx => st (fin.mem_toFinset.mp hx)) (by simpa using inj)
  omega

/-- Bound the number of components containing at least one equilibrium. -/
theorem occupied_encard :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {τ : ℝ},
      (∃ i, q i ≠ 0) → ∀ L : ℕ, ((2 : ℝ)^L)⁻¹ ≤ τ →
      (connectedComponentIn (smallField p q τ) '' {x | Equilibrium p q x}).encard ≤
        ((C * n * (L+1)^3 : ℕ) : ℕ∞) := by
  obtain ⟨C,bound⟩ := component_encard
  refine ⟨C,?_⟩
  intro n _ p q τ active L fine
  refine le_trans (encard_le_encard (image_mono ?_)) (bound (p := p) active L fine)
  intro x hx
  have ht : 0 < τ := lt_of_lt_of_le (by positivity) fine
  have pos : 0 < scale p q x := by
    rw [scale_eq]
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [hi]
    exact mul_pos (dist_pos.mpr (hx.1 i)) (slope_pos active hx.1)
  exact ⟨hx.1,by rw [hx.2,norm_zero]; positivity⟩

end
end Max.Hypotheses.PolyMax.Conditioned
