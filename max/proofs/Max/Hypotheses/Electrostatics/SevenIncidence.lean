import Max.Hypotheses.Electrostatics.SevenProjection
import Max.Hypotheses.Electrostatics.SevenSystem
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Incidences at the coordinate boundary of the weight plane

The gradient equation prevents any vanishing coordinate from being
isolated by a test vector. Two disjoint pairs of proportional coordinates
would force four coordinates to vanish simultaneously.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Module Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {W L : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}

def zeros (s : ι → ℂ) : Finset ι := Finset.univ.filter fun i => s i = 0

@[simp] theorem mem_zeros {s : ι → ℂ} {i} : i ∈ zeros s ↔ s i = 0 := by simp [zeros]

omit [Fintype ι] in
@[simp] theorem cube_zero {s : ι → ℂ} {i} : cube s i = 0 ↔ s i = 0 := by simp [cube]

/-- Limits are taken after projective rescaling, with a varying ratio. -/
structure Contact (W L : Submodule ℂ (ι → ℂ)) (a : ι → ℂ) where
  t : ℕ → ι → ℂ
  s : ι → ℂ
  sol : ∀ n, Solution W a (t n)
  mem : ∀ n, cube (t n) ∈ L
  lim : Tendsto t atTop (𝓝 s)
  nz : s ≠ 0
  varying : ∃ j k, Function.Injective (fun n => cube (t n) j / cube (t n) k)

namespace Contact

variable (C : Contact W L a)

theorem cube_mem : cube C.s ∈ L := by
  have lim : Tendsto (fun n => cube (C.t n)) atTop (𝓝 (cube C.s)) :=
    tendsto_pi_nhds.mpr fun i => ((tendsto_pi_nhds.mp C.lim i).pow 3)
  exact L.closed_of_finiteDimensional.mem_of_tendsto lim (Eventually.of_forall C.mem)

theorem cube_ne : cube C.s ≠ 0 := by
  intro eq
  exact C.nz (funext fun i => cube_zero.mp (congrFun eq i))

theorem small (hs : Sparse W) (sub : L ≤ W) : (zeros C.s).card ≤ 3 := by
  have h := hs _ (sub C.cube_mem) C.cube_ne
  simpa [zeros] using h

/-- Multiplication by the square of a disappearing root kills every
regular term. The test vector kills all other singular terms. -/
theorem no_isolate (ha : ∀ l, a l ≠ 0) {i : ι} (hi : i ∈ zeros C.s)
    {w : ι → ℂ} (hw : w ∈ W) (wi : w i ≠ 0) :
    ∃ j ∈ zeros C.s, j ≠ i ∧ w j ≠ 0 := by
  classical
  by_contra! alone
  have term (j) : Tendsto (fun n => C.t n i ^ 2 * (a j * w j / C.t n j ^ 2))
      atTop (𝓝 (if j = i then a i * w i else 0)) := by
    by_cases ji : j = i
    · subst j
      simp only [if_true, mul_div_cancel₀ _ (pow_ne_zero 2 ((C.sol _).ne i))]
      exact tendsto_const_nhds
    rw [if_neg ji]
    by_cases hj : C.s j = 0
    · simp [alone j (mem_zeros.mpr hj) ji]
    have z := tendsto_pi_nhds.mp C.lim i
    rw [mem_zeros.mp hi] at z
    simpa using (z.pow 2).mul (tendsto_const_nhds (x := a j * w j) |>.div
      ((tendsto_pi_nhds.mp C.lim j).pow 2) (pow_ne_zero 2 hj))
  have h := tendsto_finsetSum Finset.univ (fun j _ => term j)
  simp only [← Finset.mul_sum, (C.sol _).grad w hw, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  exact mul_ne_zero (ha i) wi (tendsto_nhds_unique h tendsto_const_nhds)

theorem large (ha : ∀ l, a l ≠ 0) {i} (hi : i ∈ zeros C.s) :
    1 < (zeros C.s).card := by
  obtain ⟨j, hj, ne, _⟩ := C.no_isolate ha hi (C.sol 0).mem
    (fun h => (C.sol 0).ne i (cube_zero.mp h))
  exact Finset.one_lt_card.mpr ⟨j, hj, i, hi, ne⟩

end Contact

theorem contact (hm : Many W L a) (i : ι) : ∃ C : Contact W L a, i ∈ zeros C.s := by
  obtain ⟨t, s, sol, mem, lim, nz, hi, var⟩ := boundary hm i
  exact ⟨⟨t, s, sol, mem, lim, nz, var⟩, mem_zeros.mpr hi⟩

theorem common_zero (dim : finrank ℂ W = 3) (i j : ι) :
    ∃ w ∈ W, w ≠ 0 ∧ w i = 0 ∧ w j = 0 := by
  let f : W →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun w => (w.val i, w.val j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [finrank_prod, dim])
  obtain ⟨w, hw, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have eq := LinearMap.mem_ker.mp hw
  exact ⟨w.val, w.property, fun e => nz (Subtype.ext e), congrArg Prod.fst eq, congrArg Prod.snd eq⟩

theorem no_two_pairs (dim : finrank ℂ W = 3) (hs : Sparse W) {A B : Finset ι}
    (ca : A.card = 2) (cb : B.card = 2) (dis : Disjoint A B)
    (pa : ∀ i ∈ A, ∀ j ∈ A, ∀ w ∈ W, w i = 0 → w j = 0)
    (pb : ∀ i ∈ B, ∀ j ∈ B, ∀ w ∈ W, w i = 0 → w j = 0) : False := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨w, hw, nz, wi, wj⟩ := common_zero dim i j
  have sub : A ∪ B ⊆ zeros w := by
    intro k hk
    apply mem_zeros.mpr
    rcases Finset.mem_union.mp hk with h | h
    · exact pa i hi k h w hw wi
    exact pb j hj k h w hw wj
  have h := (Finset.card_le_card sub).trans (hs w hw nz)
  rw [Finset.card_union_of_disjoint dis, ca, cb] at h
  contradiction

end
end Max.Hypotheses.Electrostatics.SevenSystem
