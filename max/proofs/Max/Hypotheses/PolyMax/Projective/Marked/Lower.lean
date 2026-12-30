import Max.Hypotheses.PolyMax.Projective.Marked.Reverse
import Max.Hypotheses.PolyMax.Projective.Sharp.Sample

/-! # Dividing out the permutations of the unmarked slots -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α x : ℝ} {y : Fin a → ℂ}
  {i : Fin a}

def point (x : ℝ) (i : Fin a) (y : Fin a → ℂ) :=
  (polynomial x y, root x (y i))

theorem point_mem (up : Upper y) (inj : Function.Injective y)
    (eq : system (offsets t) c (exponents i α) y = 0) :
    point (t 0) i y ∈ contacts t c α a := by
  have zero : (polynomial (t 0) y |>.map Complex.ofRealHom).eval (root (t 0) (y i)) = 0 := by
    rw [polynomial_map,reconstruct,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  apply restore (root_im (up i) _) (Nat.zero_lt_of_lt i.isLt) zero
  apply solution_of_injective up inj
  unfold system at eq ⊢
  rwa [← weights_at c α up (i := i) rfl]

private def move (x : ℝ) (i : Fin a) (p : (Fin a → ℂ) × Fin a) :=
  (point x i p.1,p.1 ∘ Equiv.swap i p.2)

private theorem move_inj (x : ℝ) (i : Fin a) (S : Finset (Fin a → ℂ))
    (ok : ∀ y ∈ S, Upper y ∧ Function.Injective y) :
    InjOn (move x i) (↑(S ×ˢ (Finset.univ : Finset (Fin a))) : Set ((Fin a → ℂ) × Fin a)) := by
  rintro ⟨y,j⟩ hy ⟨z,k⟩ hz eq
  have same : y i = z i :=
    root_injective x (congrArg (fun p => p.1.2) eq)
  have swap : y ∘ Equiv.swap i j = z ∘ Equiv.swap i k := congrArg Prod.snd eq
  have inj := (ok y (mem_product.mp hy).1).2.comp (Equiv.swap i j).injective
  have h : j = k := by
    apply inj
    rw [congrFun swap k]
    simp [same]
  subst k
  exact Prod.ext (funext fun l => by simpa using congrFun swap (Equiv.swap i j l)) rfl

/-- Locating the marked letter gives `a` choices for each input tuple.
The outputs over one marked polynomial occupy at most `a!` orderings. -/
theorem lower (x : ℝ) (i : Fin a) (S : Finset (Fin a → ℂ))
    (ok : ∀ y ∈ S, Upper y ∧ Function.Injective y) :
    S.card * a ≤ (S.image (point x i)).card * a.factorial := by
  let B := S.image (point x i)
  have pick (p) (h : p ∈ B) := Finset.mem_image.mp h
  choose! z hz using pick
  let F := fun p => ({p} : Finset (ℝ[X] × ℂ)) ×ˢ arrangements (z p)
  let A := S ×ˢ (Finset.univ : Finset (Fin a))
  have sub : A.image (move x i) ⊆ B.biUnion F := by
    intro v hv
    obtain ⟨⟨y,j⟩,hy,rfl⟩ := Finset.mem_image.mp hv
    have h := ok y (mem_product.mp hy).1
    have mem : point x i y ∈ B := mem_image_of_mem _ (mem_product.mp hy).1
    obtain ⟨hit,eq⟩ := hz _ mem
    refine mem_biUnion.mpr ⟨_,mem,mem_product.mpr ⟨Finset.mem_singleton_self _,?_⟩⟩
    apply mem_arrangements (x := x) (fun k => h.1 (Equiv.swap i j k)) (ok _ hit).1
      (h.2.comp (Equiv.swap i j).injective)
    refine Eq.trans ?_ (show polynomial x y = polynomial x (z (point x i y)) from
      congrArg Prod.fst eq.symm)
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [polynomial_map,polynomial_map]
    exact reconstruct_perm x y (Equiv.swap i j)
  have le := (Finset.card_le_card sub).trans (card_biUnion_le_card_mul B F a.factorial (by
    intro p _
    unfold F
    rw [card_product,Finset.card_singleton,one_mul]
    unfold arrangements
    exact Finset.card_image_le.trans (by simp [Fintype.card_perm])))
  rwa [card_image_of_injOn (move_inj x i S ok),card_product,card_univ,Fintype.card_fin] at le

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
