import Max.Hypotheses.PolyMax.Projective.Allocation.Basic
import Max.Hypotheses.PolyMax.Projective.Moments.Converse

/-! # Counting distinct reconstructed polynomials in a sample -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {x : ℝ} {y v : Fin a → ℂ} {α : ℝ}

theorem mem_arrangements (up : Upper y) (vp : Upper v) (inj : Function.Injective y)
    (same : polynomial x y = polynomial x v) : y ∈ arrangements v := by
  have hit (i : Fin a) : ∃ j, v j = y i := by
    have mem := (range_eq up vp same) ▸ (mem_image_of_mem y (mem_univ i))
    exact (mem_image.mp mem).imp fun _ h => h.2
  choose e he using hit
  have ie : Function.Injective e := fun i j eq => inj
    ((he i).symm.trans ((congrArg v eq).trans (he j)))
  exact mem_image.mpr ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp ie),
    mem_univ _,funext he⟩

theorem samples_lower (x : ℝ) (S : Finset (Fin a → ℂ))
    (ok : ∀ y ∈ S, Upper y ∧ Function.Injective y) :
    S.card ≤ a.factorial * (S.image (polynomial x)).card := by
  let T := S.image (polynomial x)
  have exists_rep (Q) (hQ : Q ∈ T) := mem_image.mp hQ
  choose! z hz using exists_rep
  have sub : S ⊆ T.biUnion (fun Q => arrangements (z Q)) := by
    intro y hy
    have hQ : polynomial x y ∈ T := mem_image_of_mem _ hy
    obtain ⟨mem,same⟩ := hz _ hQ
    exact mem_biUnion.mpr ⟨_,hQ,mem_arrangements (ok y hy).1 (ok _ mem).1
      (ok y hy).2 same.symm⟩
  refine ((Finset.card_le_card sub).trans card_biUnion_le).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => a.factorial) ?_) ?_
  · intro Q _
    unfold arrangements
    exact Finset.card_image_le.trans (by simp [Fintype.card_perm])
  simp [T,mul_comm]

theorem samples_subset (S : Finset (Fin a → ℂ))
    (ok : ∀ y ∈ S, Upper y ∧ Function.Injective y ∧
      system (offsets t) c (fun _ => 2*(α-1)) y = 0) :
    (↑(S.image (polynomial (t 0))) : Set _) ⊆ solutions t c α a := by
  intro Q hQ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
  exact solution_of_injective (ok y hy).1 (ok y hy).2.1 (ok y hy).2.2

end
end Max.Hypotheses.PolyMax.Projective.Moments
