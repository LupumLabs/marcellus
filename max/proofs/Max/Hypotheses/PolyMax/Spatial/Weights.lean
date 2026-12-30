import Max.Hypotheses.PolyMax.Planar.Support
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Spaces of signed relations

A relation is supported on a specified set and annihilates all affine
products up to the specified degree. Deleting one index costs at most
one dimension. If every nonzero relation misses at most one index, any
two independent relations give distinct projective ratios.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Planar Finset Module Submodule

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {w : ι → Space} {d : ℕ} {s : Finset ι}

private theorem add_cancel {a b : ι → ℂ} (ha : Cancels w a d) (hb : Cancels w b d) :
    Cancels w (fun i => a i + b i) d := by
  induction d generalizing a b with
  | zero => simp only [Cancels] at *; rw [sum_add_distrib, ha, hb, add_zero]
  | succ d ih =>
    rw [Cancels] at ha hb ⊢
    refine ⟨by rw [sum_add_distrib, ha.1, hb.1, add_zero], fun u r => ?_⟩
    unfold cut
    simpa only [cut, add_mul] using ih (ha.2 u r) (hb.2 u r)

private theorem mul_cancel {a : ι → ℂ} (ha : Cancels w a d) (z : ℂ) :
    Cancels w (fun i => z * a i) d := by
  induction d generalizing a with
  | zero => simp only [Cancels] at *; rw [← mul_sum, ha, mul_zero]
  | succ d ih =>
    rw [Cancels] at ha ⊢
    refine ⟨by rw [← mul_sum, ha.1, mul_zero], fun u r => ?_⟩
    unfold cut
    simpa only [cut, mul_assoc] using ih (ha.2 u r)

theorem component {a : ι → ℂ} (ha : Cancels w a d) (L : ℂ →ₗ[ℝ] ℝ) :
    Cancels w (fun i => (L (a i) : ℂ)) d := by
  induction d generalizing a with
  | zero => simp only [Cancels] at *; rw [← Complex.ofReal_sum, ← map_sum, ha]; simp
  | succ d ih =>
    rw [Cancels] at ha ⊢
    refine ⟨by rw [← Complex.ofReal_sum, ← map_sum, ha.1]; simp, fun u r => ?_⟩
    have eq (z : ℂ) (t : ℝ) : (L (z * t) : ℂ) = L z * t := by
      rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm]
    unfold cut
    simpa only [cut, eq] using ih (ha.2 u r)

def support (a : ι → ℝ) := Planar.supp (fun i => (a i : ℂ))

@[simp] theorem mem_support {a : ι → ℝ} {i : ι} : i ∈ support a ↔ a i ≠ 0 := by
  simp [support]

def relations (w : ι → Space) (s : Finset ι) (d : ℕ) : Submodule ℝ (ι → ℝ) where
  carrier := {a | support a ⊆ s ∧ Cancels w (fun i => (a i : ℂ)) d}
  zero_mem' := by
    refine ⟨by simp [support, supp], ?_⟩
    induction d with
    | zero => simp [Cancels]
    | succ d ih =>
      rw [Cancels]
      refine ⟨by simp, fun _ _ => ?_⟩
      unfold cut
      simpa using ih
  add_mem' := by
    rintro a b ⟨sa, ha⟩ ⟨sb, hb⟩
    refine ⟨fun i hi => ?_, by simpa using add_cancel ha hb⟩
    by_cases e : a i = 0
    · exact sb (mem_support.mpr (by simpa [e] using mem_support.mp hi))
    exact sa (mem_support.mpr e)
  smul_mem' := by
    rintro r a ⟨sa, ha⟩
    refine ⟨fun i hi => ?_, by simpa using mul_cancel ha r⟩
    exact sa (mem_support.mpr (fun e => mem_support.mp hi (by simp [e])))

theorem mem_relations {a : ι → ℝ} : a ∈ relations w s d ↔
    support a ⊆ s ∧ Cancels w (fun i => (a i : ℂ)) d := Iff.rfl

theorem delete [DecidableEq ι] (u : Finset ι) :
    finrank ℝ (relations w s d) ≤ finrank ℝ (relations w (s \ u) d) + u.card := by
  let V := relations w s d
  let P : V →ₗ[ℝ] (u → ℝ) := LinearMap.pi fun i => (LinearMap.proj i.val).domRestrict V
  have le : (LinearMap.ker P).map V.subtype ≤ relations w (s \ u) d := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨sub, cancel⟩ := mem_relations.mp a.property
    refine mem_relations.mpr ⟨fun i hi => mem_sdiff.mpr ⟨sub hi, fun he => ?_⟩, cancel⟩
    exact mem_support.mp hi (congrFun (LinearMap.mem_ker.mp ha) ⟨i, he⟩)
  have kr := LinearMap.finrank_range_of_inj (f := V.subtype.comp (LinearMap.ker P).subtype)
    (V.subtype_injective.comp (LinearMap.ker P).subtype_injective)
  rw [LinearMap.range_comp, range_subtype] at kr
  have kl := finrank_mono le
  rw [kr] at kl
  have rl := finrank_le P.range
  rw [finrank_pi, Fintype.card_coe] at rl
  change finrank ℝ V ≤ _
  have eq := P.finrank_range_add_finrank_ker
  omega

omit [Fintype ι] in
private theorem independent {V : Submodule ℝ (ι → ℝ)} (hd : 2 ≤ finrank ℝ V)
    {a : ι → ℝ} (ha : a ≠ 0) : ∃ b ∈ V, ∀ r : ℝ, b - r • a ≠ 0 := by
  by_contra! h
  have sub : V ≤ ℝ ∙ a := by
    intro b hb
    obtain ⟨r, hr⟩ := h b hb
    exact mem_span_singleton.mpr ⟨r, (sub_eq_zero.mp hr).symm⟩
  have l := finrank_mono sub
  rw [finrank_span_singleton ha] at l
  omega

/-- If the support lower bound is within one of the available indices,
a two-dimensional space gives a pencil with distinct nonzero ratios. -/
theorem ratios {m : ℕ} (cap : s.card ≤ m + 1)
    (bound : ∀ a ∈ relations w s d, a ≠ 0 → m ≤ (support a).card)
    (dim : 2 ≤ finrank ℝ (relations w s d)) :
    s.card = m + 1 ∧ ∃ c ∈ relations w s d, support c = s ∧
      ∃ t : ι → ℝ, Set.InjOn t s ∧ (∀ i, t i ≠ 0) ∧ t * c ∈ relations w s d := by
  classical
  let V := relations w s d
  obtain ⟨a, ha, na⟩ := exists_mem_ne_zero_of_ne_bot (p := V)
    (finrank_eq_zero.not.mp (by change 2 ≤ finrank ℝ V at dim; omega))
  obtain ⟨b, hb, ind⟩ := independent dim na
  obtain ⟨j, aj⟩ := Function.ne_iff.mp na
  change a j ≠ 0 at aj
  have sj := (mem_relations.mp ha).1 (mem_support.mpr aj)
  have eliminate (x y : ι → ℝ) (hx : x ∈ V) (hy : y ∈ V)
      (h : ∀ r : ℝ, y - r • x ≠ 0) (i : ι) (hi : i ∈ s) (ne : x i ≠ 0) :
      support (y - (y i / x i) • x) = s.erase i := by
    have sub : support (y - (y i / x i) • x) ⊆ s.erase i := by
      intro l hl
      refine mem_erase.mpr ⟨?_, (mem_relations.mp (V.sub_mem hy (V.smul_mem _ hx))).1 hl⟩
      rintro rfl
      exact mem_support.mp hl (by simp [div_mul_cancel₀ _ ne])
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem hi]
    exact le_trans (by omega : s.card - 1 ≤ m) (bound _ (V.sub_mem hy (V.smul_mem _ hx)) (h _))
  have eq := eliminate a b ha hb ind j sj aj
  have big := bound _ (V.sub_mem hb (V.smul_mem (b j / a j) ha)) (ind _)
  rw [eq, card_erase_of_mem sj] at big
  have size := card_pos.mpr (show s.Nonempty from ⟨j, sj⟩)
  refine ⟨by omega, ?_⟩
  obtain ⟨r, hr⟩ := (Set.finite_range (fun i => b i / a i)).exists_notMem
  let c := b - r • a
  have hc : c ∈ V := V.sub_mem hb (V.smul_mem r ha)
  have full : support c = s := by
    apply Subset.antisymm (mem_relations.mp hc).1
    intro i hi
    apply mem_support.mpr
    change b i - r * a i ≠ 0
    intro e
    by_cases ai : a i = 0
    · have ij : i ≠ j := fun h => aj (h ▸ ai)
      have nz := mem_support.mp (show i ∈ support (b - (b j / a j) • a) by
        rw [eq]; exact mem_erase.mpr ⟨ij, hi⟩)
      exact nz (by simpa [ai] using e)
    exact hr ⟨i, (div_eq_iff ai).mpr (sub_eq_zero.mp e)⟩
  have cn (i) (hi : i ∈ s) : c i ≠ 0 := mem_support.mp (full.symm ▸ hi)
  obtain ⟨e, he, ind'⟩ := independent dim (show c ≠ 0 from ind r)
  obtain ⟨b₀, h₀⟩ := (Set.finite_range (fun i => e i / c i)).exists_notMem
  let t := fun i => e i / c i - b₀
  refine ⟨c, hc, full, t, ?_, fun i => sub_ne_zero.mpr (fun h => h₀ ⟨i, h⟩), ?_⟩
  · intro i hi l hl eqt
    have ratio : e i / c i = e l / c l := sub_left_inj.mp eqt
    by_contra ne
    have nz := mem_support.mp (show l ∈ support (e - (e i / c i) • c) by
      rw [eliminate c e hc he ind' i hi (cn i hi)]
      exact mem_erase.mpr ⟨Ne.symm ne, hl⟩)
    exact nz (by simp [ratio, div_mul_cancel₀ _ (cn l hl)])
  · have eqt : t * c = e - b₀ • c := by
      ext i
      by_cases hi : i ∈ s
      · simp [t, sub_mul, div_mul_cancel₀ _ (cn i hi)]
      have ce := not_ne_iff.mp (fun h => hi ((mem_relations.mp hc).1 (mem_support.mpr h)))
      have ee := not_ne_iff.mp (fun h => hi ((mem_relations.mp he).1 (mem_support.mpr h)))
      simp [ce, ee]
    exact eqt.symm ▸ V.sub_mem he (V.smul_mem b₀ hc)

end
end Max.Hypotheses.PolyMax.Spatial
