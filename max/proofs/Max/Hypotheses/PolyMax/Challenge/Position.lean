import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Rational sites with all tetrahedral volumes nonzero -/

namespace Max.Hypotheses.PolyMax.Challenge

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

def edges (p : Fin n → Space) (e : Fin 4 ↪ Fin n) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => p (e i.succ) j - p (e 0) j

/-- Vacuous below four sites. -/
def GeneralPosition (p : Fin n → Space) : Prop :=
  ∀ e : Fin 4 ↪ Fin n, (edges p e).det ≠ 0

namespace GeneralPosition

theorem smul (gp : GeneralPosition p) {a : ℝ} (ha : a ≠ 0) : GeneralPosition (a • p) := by
  intro e
  have eq : edges (a • p) e = a • edges p e := by
    ext i j
    simp [edges, mul_sub]
  rw [eq, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ ha) (gp e)

theorem span (gp : GeneralPosition p) (size : 4 ≤ n) : affineSpan ℝ (range p) = ⊤ := by
  let e : Fin 4 ↪ Fin n := Fin.castLEEmb size
  let v (i : Fin 3) := p (e i.succ) - p (e 0)
  have li : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero (gp e)
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space]
  apply top_unique
  rw [← li.span_eq_top_of_card_eq_finrank (by simp [Space])]
  exact Submodule.span_le.mpr (range_subset_iff.mpr fun i =>
    vsub_mem_vectorSpan ℝ (mem_range_self (e i.succ)) (mem_range_self (e 0)))

private theorem analytic (e : Fin 4 ↪ Fin n) :
    AnalyticOnNhd ℝ (fun p => (edges p e).det) univ := by
  intro p _
  have h (i j : Fin 3) : AnalyticAt ℝ (fun a => edges a e i j) p := by
    have coord (k : Fin n) : AnalyticAt ℝ (fun a : Fin n → Space => a k j) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.proj k) :
        (Fin n → Space) →L[ℝ] ℝ).analyticAt p
    exact (coord _).sub (coord _)
  simp only [Matrix.det_fin_three]
  fun_prop

private theorem dense (e : Fin 4 ↪ Fin n) :
    Dense {p | (edges p e).det ≠ 0} := by
  intro a
  rw [mem_closure_iff_frequently]
  by_contra h
  have eq : (fun p => (edges p e).det) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    simpa only [not_frequently, mem_setOf_eq, not_ne_iff, EventuallyEq] using h
  let f : Fin 4 → Space := Fin.cases 0 (fun i => EuclideanSpace.single i 1)
  let b := Function.extend e f (fun _ => 0)
  have id : edges b e = 1 := by
    ext i j
    simp [edges, b, e.injective.extend_apply, f, Matrix.one_apply, eq_comm]
  have zero := congrFun ((analytic e).eq_of_eventuallyEq analyticOnNhd_const eq) b
  simp [id] at zero

theorem frequently_rational (p : Fin n → Space) :
    ∃ᶠ a in 𝓝 p, GeneralPosition a ∧
      ∃ v : Fin n → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = a i j := by
  let U (e : Fin 4 ↪ Fin n) := {a | (edges a e).det ≠ 0}
  have op (e) : IsOpen (U e) :=
    isOpen_ne_fun (continuousOn_univ.mp (analytic e).continuousOn) continuous_const
  have all := dense_iInter_of_isOpen op dense
  have real : DenseRange (fun a : Fin 3 → ℚ => WithLp.toLp 2 (fun i => (a i : ℝ))) := by
    have coeff : DenseRange (fun a : Fin 3 → ℚ => fun i => (a i : ℝ)) :=
      DenseRange.piMap (f := fun _ : Fin 3 => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
    exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.surjective.denseRange.comp
      coeff (PiLp.continuous_toLp 2 _)
  have rat := DenseRange.piMap (f := fun _ : Fin n => fun a : Fin 3 → ℚ =>
    WithLp.toLp 2 (fun i => (a i : ℝ))) (fun _ => real)
  have good := all.inter_of_isOpen_left rat (isOpen_iInter_of_finite op)
  apply (mem_closure_iff_frequently.mp (good p)).mono
  rintro _ ⟨gp,v,rfl⟩
  exact ⟨mem_iInter.mp gp, v, fun _ _ => rfl⟩

private theorem four {a : Fin n → Space} (gp : GeneralPosition a) (e : Fin 4 ↪ Fin n) :
    AffineIndependent ℝ (a ∘ e) := by
  have sub : GeneralPosition (a ∘ e) := fun f => gp (f.trans e)
  have full := sub.span (by decide)
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin 4),
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Space Space full,finrank_top]
  simp [Space]

private theorem independent_small {a : Fin n → Space} (gp : GeneralPosition a)
    (hn : 4 ≤ n) {ι : Type} [Fintype ι] (small : Fintype.card ι ≤ 4) (e : ι ↪ Fin n) :
    AffineIndependent ℝ (a ∘ e) := by
  let S := Finset.univ.image e
  have size : S.card ≤ 4 := Finset.card_image_le.trans (by simpa)
  obtain ⟨T,sub,eq⟩ := Finset.exists_superset_card_eq size (by simpa using hn)
  let v := (Finset.equivFinOfCardEq eq).symm
  have hi : AffineIndependent ℝ (fun i : T => a i) :=
    (affineIndependent_equiv v).mp (gp.four (v.toEmbedding.trans (Function.Embedding.subtype _)))
  let u : ι ↪ T := ⟨fun i => ⟨e i,sub (Finset.mem_image_of_mem e (Finset.mem_univ _))⟩,
    fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  exact hi.comp_embedding u

/-- Padding before perturbation handles arrays with fewer than four sites.
Independence holds simultaneously for every small subfamily. -/
theorem frequently_independent (p : Fin n → Space) :
    ∃ᶠ a in 𝓝 p, ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 4 →
      ∀ f : ι ↪ Fin n, AffineIndependent ℝ (a ∘ f) := by
  let e : Fin n ↪ Fin (n+4) := Fin.castLEEmb (by omega)
  let z : Fin (n+4) → Space := fun i => if h : i.val < n then p ⟨i.val,h⟩ else 0
  have eq : z ∘ e = p := by
    funext i
    exact dif_pos i.isLt
  have cont : Tendsto (fun y : Fin (n+4) → Space => y ∘ e) (𝓝 z) (𝓝 p) :=
    eq ▸ (continuous_pi fun i => continuous_apply (e i)).tendsto z
  intro bad
  apply GeneralPosition.frequently_rational z
  filter_upwards [cont.eventually bad] with y hy gp
  apply hy
  intro ι _ size f
  exact gp.1.independent_small (by omega) size (f.trans e)

end GeneralPosition

end
end Max.Hypotheses.PolyMax.Challenge
