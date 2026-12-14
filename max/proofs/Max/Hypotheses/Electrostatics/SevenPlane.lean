import Max.Hypotheses.Electrostatics.SevenIncidence
import Max.Hypotheses.Electrostatics.SevenTriple

/-! # From a projective plane of weights to a projective line

In the sparse system with all coefficients nonzero, a boundary limit
at a coordinate without a proportional partner must
have exactly three vanishing coordinates. Two gradient tests put these
in the coordinates required by the local rigidity theorem. Its eventual
identity cuts the weight plane by a proper linear equation.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Filter Module

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}

omit [Fintype ι] in
private theorem symmetric {i j : ι} {x : ι → ℂ} (hx : x ∈ W) (xi : x i ≠ 0)
    (h : ∀ w ∈ W, w j = 0 → w i = 0) (w : ι → ℂ) (hw : w ∈ W) (wi : w i = 0) :
    w j = 0 := by
  have he := h _ (W.sub_mem (W.smul_mem (w j) hx) (W.smul_mem (x j) hw))
    (show w j * x j - x j * w j = 0 by ring)
  simpa [wi, xi] using he

theorem singleton_coordinate (dim : finrank ℂ W = 3) (hs : Sparse W) (hm : Many W W a) :
    ∃ i, ∀ j, j ≠ i → ∃ w ∈ W, w j = 0 ∧ w i ≠ 0 := by
  classical
  by_contra! all
  obtain ⟨i, _⟩ := id hm
  obtain ⟨j, ji, hji⟩ := all i
  obtain ⟨C, hj⟩ := contact hm j
  have hi := hji _ C.cube_mem (cube_zero.mpr (mem_zeros.mp hj))
  obtain ⟨k, hk⟩ := Function.ne_iff.mp C.cube_ne
  change cube C.s k ≠ 0 at hk
  obtain ⟨l, lk, hlk⟩ := all k
  have hl : cube C.s l ≠ 0 := fun h => hk (hlk _ C.cube_mem h)
  have hzi := cube_zero.mp hi
  have hzj := mem_zeros.mp hj
  have pair (u v : ι) (imp : ∀ w ∈ W, w v = 0 → w u = 0) :
      ∀ m ∈ ({u, v} : Finset ι), ∀ n ∈ ({u, v} : Finset ι),
        ∀ w ∈ W, w m = 0 → w n = 0 := by
    have rev := symmetric (C.sol 0).mem (fun e => (C.sol 0).ne u (cube_zero.mp e)) imp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl) w hw e
    · exact e
    · exact rev w hw e
    · exact imp w hw e
    · exact e
  refine no_two_pairs dim hs (Finset.card_pair ji.symm) (Finset.card_pair lk.symm)
    ?_ (pair i j hji) (pair k l hlk)
  apply Finset.disjoint_left.mpr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro m hm hn
  have z : C.s m = 0 := by rcases hm with rfl | rfl <;> assumption
  rcases hn with rfl | rfl
  · exact hk (cube_zero.mpr z)
  · exact hl (cube_zero.mpr z)

/-- The two normalized tests isolate the first and second coordinates.
No test may isolate just one member of the vanishing triple. -/
theorem proportional_of_contact (dim : finrank ℂ W = 3)
    (ha : ∀ i, a i ≠ 0) {i : ι} (free : ∀ j, j ≠ i → ∃ w ∈ W, w j = 0 ∧ w i ≠ 0)
    (C : Contact W W a) (hi : i ∈ zeros C.s) (small : (zeros C.s).card ≤ 3) :
    ∃ (j : ι) (r : ℂ) (u : ι → ℂ), u ∈ W ∧ u i = 0 ∧ u j = 1 ∧
      ∀ᶠ n in atTop, cube (C.t n) j = r * cube (C.t n) i := by
  classical
  let x := cube (C.t 0)
  have hx : x ∈ W := (C.sol 0).mem
  have xn (l) : x l ≠ 0 := fun h => (C.sol 0).ne l (cube_zero.mp h)
  obtain ⟨j, hj, ji, _⟩ := C.no_isolate ha hi hx (xn i)
  obtain ⟨w, hw, wj, wi⟩ := free j ji
  let u := (w i)⁻¹ • w
  have hu : u ∈ W := W.smul_mem _ hw
  have ui : u i = 1 := by simp [u, wi]
  have uj : u j = 0 := by simp [u, wj]
  obtain ⟨k, hk, ki, uk⟩ := C.no_isolate ha hi hu (by rw [ui]; exact one_ne_zero)
  have kj : k ≠ j := fun h => uk (h.symm ▸ uj)
  have eq : ({i, j, k} : Finset ι) = zeros C.s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk))
    simpa [ji.symm, ki.symm, kj.symm] using small
  have hz (l) : C.s l = 0 ↔ l = i ∨ l = j ∨ l = k := by
    rw [← mem_zeros, ← eq]; simp
  let v := (x j)⁻¹ • (x - x i • u)
  have hv : v ∈ W := W.smul_mem _ (W.sub_mem hx (W.smul_mem _ hu))
  have vi : v i = 0 := by simp [v, ui]
  have vj : v j = 1 := by simp [v, uj, xn]
  have vk : v k ≠ 0 := by
    obtain ⟨l, hl, lj, vl⟩ := C.no_isolate ha hj hv (by rw [vj]; exact one_ne_zero)
    rcases (hz l).mp (mem_zeros.mp hl) with rfl | rfl | rfl
    · exact (vl vi).elim
    · exact (lj rfl).elim
    exact vl
  obtain ⟨r, _, eventual⟩ := triple_line ha C.sol C.lim C.nz hz u v hu hv ui uj vi vj uk vk
    dim C.cube_mem
  exact ⟨j, r, v, hv, vi, vj, eventual⟩

theorem restrict_to_line (dim : finrank ℂ W = 3) (hs : Sparse W)
    (ha : ∀ i, a i ≠ 0) (hm : Many W W a) :
    ∃ L < W, Many W L a := by
  obtain ⟨i, free⟩ := singleton_coordinate dim hs hm
  obtain ⟨C, hi⟩ := contact hm i
  obtain ⟨j, r, u, hu, ui, uj, ev⟩ :=
    proportional_of_contact dim ha free C hi (C.small hs le_rfl)
  let f : (ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj j - r • LinearMap.proj i
  let L := W ⊓ LinearMap.ker f
  have lt : L < W := by
    refine lt_of_le_not_ge inf_le_left fun le => ?_
    have h := LinearMap.mem_ker.mp (show u ∈ LinearMap.ker f from (le hu).2)
    simp [f, ui, uj] at h
  obtain ⟨b, c, inj⟩ := C.varying
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨L, lt, b, c, ?_⟩
  apply (Set.Ici_infinite N).image inj.injOn |>.mono
  rintro z ⟨n, hn, rfl⟩
  refine ⟨C.t n, C.sol n, ⟨C.mem n, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
  exact sub_eq_zero.mpr (hN n hn)

end
end Max.Hypotheses.Electrostatics.SevenSystem
