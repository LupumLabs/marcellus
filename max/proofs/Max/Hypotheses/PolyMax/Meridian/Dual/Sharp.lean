import Max.Hypotheses.PolyMax.Meridian.Dual
import Max.Hypotheses.PolyMax.Meridian.Dual.Samples

/-! # Attaining the scalar line bound with positive charges

Translate a line slightly off a positive collinear array. The signs
around each pole persist. There is a projected zero near every site
and in every intervening gap. The upper bound leaves no other zeros.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q t : Fin (n+1) → ℝ} {p : Fin (n+1) → Space} {a e v : Space}

private theorem brackets {f : ℝ → ℝ} {L R : Fin (n+1) → ℝ}
    (width : ∀ i, L i < R i) (spread : ∀ i j, i < j → R i < L j)
    (signs : ∀ i, f (L i) < 0 ∧ 0 < f (R i)) (cont : Continuous f) :
    ∃ T : Finset ℝ, T.card = 2*n+1 ∧ ∀ t ∈ T, f t = 0 := by
  classical
  have site (i) := intermediate_value_Ioo (width i).le cont.continuousOn (signs i)
  have gap (j : Fin n) := intermediate_value_Ioo'
    (spread j.castSucc j.succ Fin.castSucc_lt_succ).le cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f (L j.succ)) (f (R j.castSucc)) from
      ⟨(signs j.succ).1, (signs j.castSucc).2⟩)
  choose x xs xz using site
  choose y ys yz using gap
  have inc : StrictMono x := fun i j lt => (xs i).2.trans ((spread i j lt).trans (xs j).1)
  have edges (j : Fin n) : x j.castSucc < y j ∧ y j < x j.succ :=
    ⟨(xs _).2.trans (ys j).1, (ys j).2.trans (xs _).1⟩
  have inc' : StrictMono y := fun i j lt =>
    (edges i).2.trans_le ((inc.monotone (show i.succ ≤ j.castSucc from lt)).trans (edges j).1.le)
  have dis : Disjoint (univ.image x) (univ.image y) := by
    apply disjoint_left.mpr
    intro u hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,eq⟩ := mem_image.mp hy
    by_cases le : i ≤ j.castSucc
    · exact ((inc.monotone le).trans_lt (edges j).1).ne eq.symm
    · exact ((edges j).2.trans_le (inc.monotone
        (show j.succ ≤ i from Nat.succ_le_of_lt (lt_of_not_ge le)))).ne eq
  refine ⟨univ.image x ∪ univ.image y, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, card_image_of_injective _ inc.injective,
      card_image_of_injective _ inc'.injective, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  · intro u h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact xz i
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact yz j

/-- For arbitrary positive strengths and site spacings, every sufficiently
small parallel translation missing the sites realizes the upper bound. -/
theorem sharp_near_axis (pos : ∀ i, 0 < q i) (unit : ‖e‖ = 1) (he : 0 < ⟪e,v⟫)
    (line : ∀ i, a + t i • e = p i) (order : StrictMono t) :
    ∀ᶠ b in 𝓝 a, (∀ s : ℝ, ∀ i, b + s • e ≠ p i) →
      ∃ T : Finset ℝ, T.card = 2*n+1 ∧
        ∀ s, s ∈ T ↔ ⟪field p q (b + s • e),v⟫ = 0 := by
  classical
  obtain ⟨L,R,width,spread,stable⟩ := alternating_samples pos unit he line order
  filter_upwards [stable] with b signs away
  have cont : Continuous (fun s : ℝ => ⟪field p q (b + s • e),v⟫) :=
    continuous_iff_continuousAt.mpr fun s => ((analyticAt_field (away s) q).continuousAt.comp
      (f := fun s : ℝ => b + s • e) (continuousAt_const.add
        (continuousAt_id.smul continuousAt_const))).inner continuousAt_const
  obtain ⟨T,card,roots⟩ := brackets width spread signs cont
  refine ⟨T,card,fun s => ⟨roots s,fun h => ?_⟩⟩
  by_contra fresh
  have bnd := count_component pos b unit he (insert s T) (by
    intro u hu
    refine ⟨away u, ?_⟩
    rcases mem_insert.mp hu with rfl | ht
    · exact h
    exact roots u ht)
  rw [card_insert_of_notMem fresh, card] at bnd
  omega

/-- Parallel lines at every sufficiently small nonzero height realize
2N−1 scalar zeros. These need not be full field zeros. -/
theorem sharp_parallel (pos : ∀ i, 0 < q i) (order : StrictMono t) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∃ T : Finset ℝ, T.card = 2*n+1 ∧ ∀ s, s ∈ T ↔ (force t q (s,h)).1 = 0 := by
  let e : Space := EuclideanSpace.single 0 1
  let b (h : ℝ) : Space := !₂[0,h,0]
  have chart (s h : ℝ) : b h + s • e = plane (s,h) := by
    ext i
    fin_cases i <;> simp [e,b,plane]
  have near := sharp_near_axis (p := axis ∘ t) (a := b 0) (v := e) (e := e)
    pos (by simp [e]) (by simp [e]) (fun i => chart (t i) 0) order
  have lim : Tendsto b (𝓝[≠] (0:ℝ)) (𝓝 (b 0)) :=
    (show Continuous b from includePlane.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually near,self_mem_nhdsWithin] with h good nh
  obtain ⟨T,card,roots⟩ := good (fun s i hit =>
    nh (show h = 0 from congrArg (fun y : Space => y 1) ((chart s h).symm.trans hit)))
  refine ⟨T,card,fun s => ?_⟩
  rw [roots, chart]
  simp [e, force, EuclideanSpace.inner_single_right]

end
end Max.Hypotheses.PolyMax.Meridian
