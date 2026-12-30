import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainRetain

/-! # A gain of five regular equilibria at a cyclic saddle

The input can be any finite regular sample containing the chosen
root. The two disjoint ranges contain every continued sample point
except that root, and six new points in its place. Additional roots
of the perturbed array are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainCount

open Electrostatics Challenge Filter Topology Set Scale Limit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Space} {S : Set Space}

theorem active (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (off : ∀ i, s ≠ p i)
    (a : Space) {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (Scale.insert p s a t) ∧
      ∀ i, load q c t i ≠ 0 := by
  have near : Tendsto (fun t => point s t a) (𝓝[>] (0:ℝ)) (𝓝 s) := by
    have cont : Continuous (fun t => point s t a) := by unfold point; fun_prop
    simpa [point] using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have fresh : (range p)ᶜ ∈ 𝓝 s :=
    (finite_range p).isClosed.isOpen_compl.mem_nhds (fun ⟨i,e⟩ => off i e.symm)
  filter_upwards [near.eventually fresh,self_mem_nhdsWithin] with t ht (pos : 0 < t)
  refine ⟨Fin.cons_injective_iff.mpr ⟨ht,hp⟩,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact mul_ne_zero (pow_ne_zero 3 pos.ne') hc
  | succ i => exact hq i

theorem gain (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (fin : S.Finite)
    (reg : ∀ x ∈ S, Nondegenerate p q x) (mem : s ∈ S)
    (nz : GainPencil.test (linear p q s) ≠ 0) :
    ∃ a c, c ≠ 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (Scale.insert p s a t) ∧
      (∀ i, load q c t i ≠ 0) ∧ S.encard + 5 ≤
        (nondegenerateEquilibria (load q c t) (Scale.insert p s a t)).encard := by
  let T := S \ {s}
  letI : Finite T := finite_coe_iff.mpr fin.sdiff
  obtain ⟨U,hu,keep⟩ := GainRetain.keep (s := s) (z := fun i : T => (i : Space))
    Subtype.val_injective (fun i => reg _ i.property.1) (fun i => i.property.2)
  obtain ⟨a,c,hc,lift⟩ := GainLift.six (reg _ mem) nz
  refine ⟨a,c,hc,?_⟩
  filter_upwards [active hp hq (reg _ mem).1.1 a hc,keep a c,lift U hu]
    with t ok old born
  obtain ⟨y,iy,hy⟩ := old
  obtain ⟨z,iz,hz⟩ := born
  have disj : Disjoint (range y) (range z) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    exact (hy i).1 (e ▸ (hz j).1)
  have six : 6 ≤ (range z).encard := by
    simpa [ENat.card_eq_coe_fintype_card] using iz.encard_range
  refine ⟨ok.1,ok.2,?_⟩
  calc
    S.encard + 5 = T.encard + 6 := by
      rw [← encard_sdiff_singleton_add_one mem,add_assoc]
      norm_num [T]
    _ ≤ (range y).encard + (range z).encard := add_le_add iy.encard_range six
    _ = (range y ∪ range z).encard := (encard_union_eq disj).symm
    _ ≤ _ := encard_mono (union_subset
      (range_subset_iff.mpr fun i => mem_nondegenerate_iff.mpr (hy i).2)
      (range_subset_iff.mpr fun i => mem_nondegenerate_iff.mpr (hz i).2))

theorem bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (fin : S.Finite)
    (reg : ∀ x ∈ S, Nondegenerate p q x) (mem : s ∈ S)
    (nz : GainPencil.test (linear p q s) ≠ 0) : S.encard + 5 ≤ maxCount (n+1) := by
  obtain ⟨_,_,_,h⟩ := gain hp hq fin reg mem nz
  obtain ⟨_,sites,live,size⟩ := h.exists
  exact size.trans ((encard_mono (le_isolated _ (fun _ h => h))).trans
    (isolated_le_maxCount sites live))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainCount
