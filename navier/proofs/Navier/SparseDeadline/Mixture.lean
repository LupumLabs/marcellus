import Navier.SparseDeadline
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Existence of sparse real deadline certificates

Finite Helly selects scheduled stages. Separating their jointly realized
score vectors from the open negative orthant gives weights for those stages.
For exact affine rows on the full cube these weights pass the algebraic checker.
-/

open scoped BigOperators
open Set

namespace Navier.SparseDeadline

/-- Positive weighting follows by separating the compatible score vectors from
the open negative orthant. The score set may be open or unbounded. -/
theorem positive_score_mixture {I : Type*} [Fintype I]
    (F : Set (I → ℝ)) (realized : F.Nonempty) (conv : Convex ℝ F)
    (hit : ∀ x ∈ F, ∃ i, 0 ≤ x i) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧ ∀ x ∈ F, 0 ≤ ∑ i, w i * x i := by
  classical
  let negativeOrthant : Set (I → ℝ) := Set.pi univ (fun _ => Iio 0)
  have orthantConvex : Convex ℝ negativeOrthant := convex_pi fun _ _ => convex_Iio 0
  have orthantOpen : IsOpen negativeOrthant := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have disjoint : Disjoint negativeOrthant F := Set.disjoint_left.mpr fun _ hx hy => by
    obtain ⟨i,up⟩ := hit _ hy
    exact (hx i (Set.mem_univ i)).not_ge up
  obtain ⟨L,u,below,above⟩ := geometric_hahn_banach_open orthantConvex orthantOpen conv disjoint
  have extendsToClosure : closure negativeOrthant ⊆ {x | L x ≤ u} :=
    closure_minimal (fun x hx => (below x hx).le) (isClosed_le L.continuous continuous_const)
  have closedBound {x : I → ℝ} (hx : ∀ i, x i ≤ 0) : L x ≤ u := by
    apply extendsToClosure
    apply mem_closure_pi.mpr
    intro i _
    simpa only [closure_Iio,Set.mem_Iic] using hx i
  have uNonnegative : 0 ≤ u := by simpa using closedBound (x := 0) (fun _ => le_rfl)
  have nonpos {x : I → ℝ} (hx : ∀ i, x i ≤ 0) : L x ≤ 0 := by
    by_contra! positive
    let k := (u+1) / L x
    have kpos : 0 < k := div_pos (by linarith) positive
    have bound := closedBound (x := k • x) (fun i => mul_nonpos_of_nonneg_of_nonpos kpos.le (hx i))
    rw [map_smul,smul_eq_mul] at bound
    change (u+1) / L x * L x ≤ u at bound
    rw [div_mul_cancel₀ _ positive.ne'] at bound
    linarith
  let w := fun i : I => L (Pi.single i 1)
  have wNonnegative (i : I) : 0 ≤ w i := by
    have negE (j : I) : -((Pi.single i (1 : ℝ) : I → ℝ) j) ≤ 0 := by
      by_cases eq : j = i <;> simp [eq]
    have h := nonpos (x := -(Pi.single i 1)) negE
    simpa only [map_neg,neg_nonpos] using h
  have repr (x : I → ℝ) : L x = ∑ i, w i * x i := by
    calc
      L x = L (∑ i, Pi.single i (x i)) := congrArg L (Finset.univ_sum_single x).symm
      _ = ∑ i, w i * x i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have single : Pi.single i (x i) = (x i) • (Pi.single i (1 : ℝ)) := by
          ext j
          by_cases eq : j = i <;> simp [Pi.smul_apply,eq]
        rw [single,map_smul,smul_eq_mul,mul_comm]
  have weightPositive : 0 < ∑ i, w i := by
    by_contra! zeroSum
    have zeroWeight (i : I) : w i = 0 := le_antisymm
      ((Finset.single_le_sum (fun k _ => wNonnegative k) (Finset.mem_univ i)).trans zeroSum) (wNonnegative i)
    have zeroL (x : I → ℝ) : L x = 0 := by simp [repr,zeroWeight]
    have neg : (fun _ : I => (-1 : ℝ)) ∈ negativeOrthant := by
      intro i _
      change (-1 : ℝ) < 0
      norm_num
    obtain ⟨x,hx⟩ := realized
    have lo := below _ neg
    have hi := above x hx
    rw [zeroL] at lo hi
    exact lo.not_ge hi
  exact ⟨w,wNonnegative,weightPositive,fun x hx => (repr x ▸ (uNonnegative.trans (above x hx)))⟩

/-- Exact affine scores on one nonempty convex latent set admit a sparse real
weighted deadline certificate. Each weight is attached to its original occurrence. -/
theorem sparse_affine_mixture {J E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (visits : Finset J) (F : Set E) (realized : F.Nonempty) (feasible : Convex ℝ F)
    (rows : J → E →ᵃ[ℝ] ℝ) (margin : ℝ)
    (hit : ∀ x ∈ F, ∃ j ∈ visits, margin ≤ rows j x) :
    ∃ used ⊆ visits, used.card ≤ Module.finrank ℝ E + 1 ∧ ∃ w : ↥used → ℝ,
      (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧
        ∀ x ∈ F, (∑ i, w i) * margin ≤ ∑ i, w i * rows i.val x := by
  obtain ⟨x,hx⟩ := realized
  obtain ⟨j,hj,_⟩ := hit x hx
  have cv (k : J) : Convex ℝ {y | y ∈ F ∧ rows k y < margin} :=
    feasible.inter (Convex.affine_preimage (rows k) (convex_Iio margin))
  obtain ⟨used,sub,card,good⟩ := sparse_deadline visits ⟨j,hj⟩ F (fun k => rows k) margin (fun k _ => cv k) hit
  let lift : E →ᵃ[ℝ] (↥used → ℝ) := AffineMap.pi (fun k : ↥used => rows k.val - AffineMap.const ℝ E margin)
  have crossed : ∀ z ∈ lift '' F, ∃ i, 0 ≤ z i := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨k,hk,h⟩ := good y hy
    exact ⟨⟨k,hk⟩,sub_nonneg.mpr h⟩
  obtain ⟨w,nn,pos,lower⟩ := positive_score_mixture (lift '' F) ⟨lift x,x,hx,rfl⟩ (feasible.affine_image lift) crossed
  refine ⟨used,sub,card,w,nn,pos,?_⟩
  intro y hy
  have val := lower (lift y) ⟨y,hy,rfl⟩
  change 0 ≤ ∑ i, w i * (rows i.val y - margin) at val
  simpa only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sub_nonneg] using val

private noncomputable def affine (p : AffineRow ℝ ι) [Fintype ι] : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ p.offset + (∑ i, p.coefficient i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

private theorem affine_eval [Fintype ι] (p : AffineRow ℝ ι) (x : ι → ℝ) : affine p x = p.eval x := by
  simp [affine,AffineRow.eval,smul_eq_mul]

/-- Completeness for exact real rows and arbitrary real weights on the full
cube. The witness weights are unrestricted real numbers. -/
theorem sparse_exact_cube_certificate {J ι : Type*} [Fintype ι] (visits : Finset J)
    (rows : J → AffineRow ℝ ι) (margin : ℝ)
    (hit : ∀ x, InCube x → ∃ j ∈ visits, margin ≤ (rows j).eval x) :
    ∃ used ⊆ visits, used.card ≤ Fintype.card ι + 1 ∧ ∃ w : J → ℝ,
      Accepts used rows w (fun _ => 0) margin := by
  classical
  let cube : Set (ι → ℝ) := {x | InCube x}
  have zero : (0 : ι → ℝ) ∈ cube := fun _ => by simp
  have cv : Convex ℝ cube := by
    have eq : cube = Set.pi Set.univ (fun _ => Icc (-1) 1) := by
      ext x
      simp [cube,InCube,Set.pi,abs_le]
    rw [eq]
    exact convex_pi fun _ _ => convex_Icc _ _
  obtain ⟨used,sub,card,weights,nn,pos,weighted⟩ :=
    sparse_affine_mixture visits cube ⟨0,zero⟩ cv (fun j => affine (rows j)) margin
      (fun x hx => by simpa only [affine_eval] using hit x hx)
  let w (j : J) : ℝ := if h : j ∈ used then weights ⟨j,h⟩ else 0
  have sumPoint (f : J → ℝ) :
      ∑ j ∈ used, w j * f j = ∑ i : ↥used, weights i * f i.val := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    simp [w,i.property]
  have sumW : ∑ j ∈ used, w j = ∑ i, weights i := by simpa using sumPoint (fun _ => 1)
  refine ⟨used,sub,by simpa using card,w,?_,sumW ▸ pos,?_⟩
  · intro j hj
    exact ⟨by simpa [w,hj] using nn ⟨j,hj⟩,le_rfl⟩
  · apply ((combine used rows w (fun _ => 0)).le_cubeMin_iff _).mpr
    intro x inside
    rw [combine_eval]
    simp only [sub_zero,sumW,sumPoint]
    simpa only [affine_eval] using weighted x inside

end Navier.SparseDeadline
