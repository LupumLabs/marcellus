import Max.Hypotheses.PolyMax.Balance.Variation.Profiles
import Max.Hypotheses.PolyMax.Balance.Variation.Ordered

/-! # The sign pattern at the top of the count

If counting singular points twice gives more than twice the ambient
dimension, the line of displacement relations has distinct slopes.
In slope order the charges alternate with at most one exception.
-/

namespace Max.Hypotheses.PolyMax.Balance.Variation

open Electrostatics Module Five PowerKernel Transverse Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {q : ι → ℝ}

private theorem ordered {s : ι → ℝ} {d : ℕ} (hq : ∀ i, q i ≠ 0)
    (size : (univ.image s).card = d + 2) (inj : Function.Injective s)
    (lower : ∀ B, Aligned s q B → d ≤ B.length) :
    ∃ e : Fin (d+2) ≃ ι, StrictMono (s ∘ e) ∧ d ≤ changes (q ∘ e) := by
  let S := univ.image s
  let f (i : ι) : S := ⟨s i, mem_image_of_mem s (mem_univ _)⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j h => inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact ⟨i, rfl⟩
  let g := Equiv.ofBijective f bij
  let e := (S.orderIsoOfFin size).toEquiv.trans g.symm
  have he (i : Fin (d + 2)) : s (e i) = S.orderIsoOfFin size i :=
    congrArg Subtype.val (g.apply_symm_apply _)
  have mono : StrictMono (s ∘ e) := by
    intro i j h
    simp only [Function.comp_apply, he]
    exact (S.orderIsoOfFin size).strictMono h
  refine ⟨e, mono, ?_⟩
  obtain ⟨B, len, align⟩ := aligned_of_strictMono mono (c := q ∘ e) (fun i => hq (e i))
  rw [← len]
  apply lower
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  exact align i j

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {x : V}

/-- Rigidity above `2d` with singular exceptional points counted twice.
All `d + 2` sites are needed. An affine parametrization of the entire
displacement kernel orders the charges with at least `d` sign changes
in the `d + 1` consecutive gaps. -/
theorem extreme (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hd : 2 ≤ finrank ℝ V) (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (fin : {y | Exceptional p q y}.Finite)
    (many : ↑(2 * finrank ℝ V) < {y | Exceptional p q y}.encard +
      {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard) :
    Fintype.card ι = finrank ℝ V + 2 ∧ finrank ℝ V ≤ 2 * minority q ∧
    ∃ (s : ι → ℝ) (e : Fin (finrank ℝ V + 2) ≃ ι),
      StrictMono (s ∘ e) ∧ finrank ℝ V ≤ changes (q ∘ e) ∧
      ∀ m, combine p x m = 0 ↔ ∃ u v : ℝ, ∀ i, m i = weight p q x i * (u + v * s i) := by
  classical
  have ex := exceptional_of_off_span hx off
  have iso := isolated fin off
  have bad : ¬ProfileBound p q x (finrank ℝ V - 1) := by
    intro h
    have small := (of_profile hq size hx off fin (fun _ => by omega) h).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ finrank ℝ V)] at small
    exact many.not_ge small
  unfold ProfileBound at bad
  push Not at bad
  obtain ⟨j, s, fixed, ne, rel, T, U, sub, pos, rows, marks, big⟩ := bad
  have lower (B : List ℝ) (h : Aligned s q B) : finrank ℝ V ≤ B.length := by
    have := line_bound hq size ex off iso fixed ne rel sub pos rows marks h
    omega
  have slopes : T.card + U.card < (univ.image s).card := by
    by_contra! bound
    obtain ⟨z, hz⟩ := normal off
    apply ne
    apply slope_zero hq ex hz iso fixed rel
    intro a
    exact mem_of_marked (by norm_num : (0 : ℝ) < 2 / 3) sub pos rows marks bound
      (value (2 / 3) a)
  have le := card_image_le (s := univ) (f := s)
  rw [card_univ] at le
  have n : Fintype.card ι = finrank ℝ V + 2 := by omega
  have count : (univ.image s).card = finrank ℝ V + 2 := by omega
  have inj : Function.Injective s := by
    have same : (univ.image s).card = (univ : Finset ι).card := by rw [card_univ, n, count]
    simpa using card_image_iff.mp same
  obtain ⟨B, len, h⟩ := aligned_minority q s
  obtain ⟨e, mono, gaps⟩ := ordered hq count inj lower
  refine ⟨n, (lower B h).trans len.le, s, e, mono, gaps, fun m => ⟨?_, ?_⟩⟩
  · exact affine_of_kernel hq size ex off iso fixed ne (rel x)
  rintro ⟨u, v, eq⟩
  have form : m = u • weight p q x + v • (fun i => weight p q x i * s i) := by
    funext i
    rw [eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [form, map_add, map_smul, map_smul, combine_zero ex, rel, smul_zero, smul_zero, add_zero]

end
end Max.Hypotheses.PolyMax.Balance.Variation
