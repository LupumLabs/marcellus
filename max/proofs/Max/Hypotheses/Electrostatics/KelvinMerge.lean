import Max.Hypotheses.Electrostatics.KelvinProjection

/-! # Merging coincident coordinate lines at a boundary

At a proportional pair, pass to a subsequence with fixed root ratio.
Combine the two gradient terms, dropping both when they cancel. A contact
with at most four zeros then has at most three in the smaller system.
Triple rigidity rules this out at an unpaired coordinate with all ratios
injective.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open Filter Topology Module

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ} {i j l : ι}

namespace Contact

variable (A : Contact W W a)

private theorem fixed_root_ratio (pair : ∀ w ∈ W, w j = 0 → w l = 0) :
    ∃ (c : ℂ) (φ : ℕ → ℕ), c ≠ 0 ∧ StrictMono φ ∧
      (∀ n, A.t (φ n) l = c * A.t (φ n) j) ∧ ∀ w ∈ W, w l = c ^ 3 * w j := by
  let r (n) := A.t n l / A.t n j
  have eq (n w) (hw : w ∈ W) : w l = (r n) ^ 3 * w j := by
    have h := pair _ (W.sub_mem (W.smul_mem (cube (A.t n) j) hw)
      (W.smul_mem (w j) (A.sol n).mem)) (by simp [mul_comm])
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cube] at h
    unfold r
    rw [div_pow]
    field_simp [(A.sol n).ne]
    linear_combination h
  have finite : (Set.range r).Finite := by
    apply (Polynomial.finite_setOf_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 3) (r 0 ^ 3))).subset
    rintro _ ⟨n, rfl⟩
    have h := (eq n _ (A.sol 0).mem).symm.trans (eq 0 _ (A.sol 0).mem)
    have ne : cube (A.t 0) j ≠ 0 := pow_ne_zero _ ((A.sol 0).ne j)
    simpa [Polynomial.IsRoot, sub_eq_zero] using mul_right_cancel₀ ne h
  obtain ⟨c, inf⟩ : ∃ c, {n | r n = c}.Infinite := by
    by_contra! small
    apply Set.infinite_univ (α := ℕ)
    apply Set.Finite.of_finite_fibers r (by rw [Set.image_univ]; exact finite)
    exact fun x _ => (small x).subset fun _ h => h.2
  letI := inf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat {n | r n = c}
  let φ (n) := (e n).val
  have rc (n) : r (φ n) = c := (e n).property
  have ne : c ≠ 0 := (rc 0).symm.trans_ne (div_ne_zero ((A.sol _).ne l) ((A.sol _).ne j))
  refine ⟨c, φ, ne, fun _ _ h => e.strictMono h, fun n => ?_, fun w hw => ?_⟩
  · exact (div_eq_iff ((A.sol _).ne j)).mp (rc n)
  · rw [← rc 0]; exact eq _ _ hw

private theorem restricted (dim : finrank ℂ W = 3)
    (free : Free W i) (hi : i ∈ zeros A.s)
    (inj : ∀ k, k ≠ i → Function.Injective (fun n => cube (A.t n) i / cube (A.t n) k))
    (B : Finset ι) (ib : i ∈ B) (miss : ∀ k, k ∉ B → A.s k = 0)
    (faithful : ∀ w ∈ W, (∀ k ∈ B, w k = 0) → w = 0)
    (φ : ℕ → ℕ) (inc : StrictMono φ) (b : ι → ℂ) (active : ∀ k ∈ B, b k ≠ 0)
    (grad : ∀ n, ∀ w ∈ W, ∑ k ∈ B, b k * w k / A.t (φ n) k ^ 2 = 0)
    (count : (B.filter (fun k => A.s k = 0)).card ≤ 3) : False := by
  classical
  let I : B := ⟨i, ib⟩
  let F : W →ₗ[ℂ] (B → ℂ) := (LinearMap.funLeft ℂ ℂ Subtype.val).comp W.subtype
  have inject : Function.Injective F := by
    intro u v eq
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply faithful _ (u - v).property
    intro k hk
    exact sub_eq_zero.mpr (congrFun eq ⟨k, hk⟩)
  let L := LinearMap.range F
  have rank : finrank ℂ L = 3 := (LinearEquiv.ofInjective F inject).finrank_eq.symm.trans dim
  let t (n : ℕ) (k : B) := A.t (φ n) k
  let s (k : B) := A.s k
  have sol (n) : Solution L (fun k : B => b k) (t n) := by
    refine ⟨fun k => (A.sol _).ne _, ⟨⟨_, (A.sol (φ n)).mem⟩, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (Finset.sum_attach B (fun k => b k * w.val k / A.t (φ n) k ^ 2)).trans
      (grad n w.val w.property)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp A.nz
  have kb : k ∈ B := by_contra fun h => hk (miss k h)
  have ki : k ≠ i := by rintro rfl; exact hk (mem_zeros.mp hi)
  have inj' (j : B) (ji : j ≠ I) :
      Function.Injective (fun n => cube (t n) I / cube (t n) j) :=
    (inj j.val (fun h => ji (Subtype.ext h))).comp inc.injective
  let D : Contact L L (fun k : B => b k) :=
    ⟨t, s, sol, fun n => (sol n).mem,
      tendsto_pi_nhds.mpr fun j => (A.lim.apply_nhds j.val).comp inc.tendsto_atTop,
      fun h => hk (congrFun h ⟨k, kb⟩), I, ⟨k, kb⟩, (inj k ki).comp inc.injective⟩
  have unpaired : Free L I := by
    intro j ji
    obtain ⟨w, hw, wj, wi⟩ := free j (fun h => ji (Subtype.ext h))
    exact ⟨F ⟨w, hw⟩, ⟨_, rfl⟩, wj, wi⟩
  have low := D.four_zeros rank (fun k => active k k.property) unpaired
    (mem_zeros.mpr (show A.s i = 0 from mem_zeros.mp hi)) inj'
  have sub : (zeros D.s).card ≤ (B.filter (fun k => A.s k = 0)).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun k h => Finset.mem_filter.mpr ⟨k.property, show D.s k = 0 from mem_zeros.mp h⟩) Subtype.val_injective.injOn
  omega

/-- Every vanishing coordinate on a four-zero contact is unpaired if one
is unpaired and all ratios with that numerator vary injectively. -/
theorem free_zeros (dim : finrank ℂ W = 3) (ha : ∀ k, a k ≠ 0)
    (support : ∀ w ∈ W, w ≠ 0 → 4 ≤ (Finset.univ.filter fun k => w k ≠ 0).card)
    (free : Free W i) (hi : i ∈ zeros A.s)
    (inj : ∀ k, k ≠ i → Function.Injective (fun n => cube (A.t n) i / cube (A.t n) k))
    (small : (zeros A.s).card ≤ 4) {l : ι} (hl : l ∈ zeros A.s) : Free W l := by
  classical
  intro j jl
  by_contra! pair
  obtain ⟨c, φ, nc, inc, roots, law⟩ := A.fixed_root_ratio pair
  have hj : j ∈ zeros A.s := by
    apply mem_zeros.mpr
    apply cube_zero.mp
    exact (mul_eq_zero.mp ((law _ A.cube_mem).symm.trans
      (cube_zero.mpr (mem_zeros.mp hl)))).resolve_left (pow_ne_zero _ nc)
  have il : i ≠ l := by
    rintro rfl
    obtain ⟨w, hw, wj, wi⟩ := free j jl
    exact wi (pair _ hw wj)
  have ij : i ≠ j := by
    rintro rfl
    obtain ⟨w, hw, wl, wi⟩ := free l il.symm
    exact wi ((mul_eq_zero.mp ((law _ hw).symm.trans wl)).resolve_left (pow_ne_zero _ nc))
  let b (k : ι) := if k = j then a j + c * a l else a k
  let B := (Finset.univ.erase l).filter fun k => b k ≠ 0
  have inside (k) (kl : k ≠ l) (kj : k ≠ j) : k ∈ B := by simp [B, b, kl, kj, ha]
  have miss (k) (out : k ∉ B) : k = j ∨ k = l :=
    by_contra fun h => out (inside k (not_or.mp h).2 (not_or.mp h).1)
  refine A.restricted dim free hi inj B (inside i il ij) ?_ ?_ φ inc b
    (fun k hk => (Finset.mem_filter.mp hk).2) ?_ ?_
  · intro k hk
    rcases miss k hk with rfl | rfl <;> exact mem_zeros.mp (by assumption)
  · intro w hw all
    by_contra ne
    have sub : (Finset.univ.filter fun k => w k ≠ 0) ⊆ ({j, l} : Finset ι) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact miss k (fun h => (Finset.mem_filter.mp hk).2 (all k h))
    have h := (support w hw ne).trans (Finset.card_le_card sub)
    rw [Finset.card_pair jl] at h
    contradiction
  · intro n w hw
    have eq (k : ι) : b k * w k / A.t (φ n) k ^ 2 =
        a k * w k / A.t (φ n) k ^ 2 +
          if k = j then a l * w l / A.t (φ n) l ^ 2 else 0 := by
      by_cases kj : k = j
      · subst k
        simp only [b, if_true, roots, law _ hw]
        field_simp [(A.sol (φ n)).ne]
      simp [b, kj]
    have extend : ∑ k ∈ B, b k * w k / A.t (φ n) k ^ 2 =
        ∑ k ∈ Finset.univ.erase l, b k * w k / A.t (φ n) k ^ 2 := by
      apply Finset.sum_filter_of_ne
      intro k _ ne zero
      exact ne (by rw [zero, zero_mul, zero_div])
    rw [extend]
    simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_erase,
      Finset.mem_univ, jl, ne_eq, not_false_eq_true, and_self, if_true]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ l), (A.sol (φ n)).grad _ hw]
  · have sub : B.filter (fun k => A.s k = 0) ⊆ (zeros A.s).erase l := by
      intro k hk
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1,
        mem_zeros.mpr e⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hl] at h
    omega

end Contact
end Max.Hypotheses.Electrostatics.SevenSystem
