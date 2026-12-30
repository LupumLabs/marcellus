import Max.Hypotheses.PolyMax.Scratch.Diagonal.Roots
import Max.Hypotheses.PolyMax.Persistence

/-! # Arrays on one common level of the electric field

The original weighted determinant is diagonal on every such array, including
levels other than zero. Only selected points are assumed regular. Simultaneous
persistence below is designed for comparing extremal counts across targets.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Level

open Electrostatics Secant
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {c x y : Space}

structure Regular (p : I → Space) (q : I → ℝ) (c x : Space) : Prop where
  off : ∀ i, x ≠ p i
  value : field p q x = c
  bij : Function.Bijective (fderiv ℝ (field p q) x)

structure Sample (p : I → Space) (q : I → ℝ) (c : Space) (z : J → Space) : Prop where
  inj : Function.Injective z
  reg : ∀ j, Regular p q c (z j)

theorem zero_iff : Regular p q 0 x ↔ Nondegenerate p q x :=
  ⟨fun h => ⟨⟨h.off,h.value⟩,h.bij⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem vanish (hx : Regular p q c x) (hy : Regular p q c y) (ne : x ≠ y) :
    (B p q x y).det = 0 := by
  by_contra nz
  have h : B p q x y (x-y) = 0 := by rw [secant hx.off hy.off,hx.value,hy.value,sub_self]
  exact sub_ne_zero.mpr ne (((det_ne_iff_bijective _).mp nz).1 (h.trans (map_zero _).symm))

variable {z : J → Space}

theorem diagonal [DecidableEq J] (s : Sample p q c z) (W : J → J → ℝ) :
    Roots.sample p q z W =
      Matrix.diagonal fun i => W i i * (fderiv ℝ (field p q) (z i)).det := by
  ext i j
  rw [Roots.sample,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl,derivative (s.reg i).off]
  rw [if_neg eq,vanish (s.reg i) (s.reg j) (s.inj.ne eq),mul_zero]

theorem rank [Fintype J] (s : Sample p q c z) {W : J → J → ℝ} (live : ∀ i, W i i ≠ 0) :
    (Roots.sample p q z W).rank = Fintype.card J := by
  classical
  apply Matrix.rank_of_isUnit
  rw [diagonal s,Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (live i) ((det_ne_iff_bijective _).mpr (s.reg i).bij)

theorem count [Fintype J] {k : ℕ} (cert : Roots.Certificate p q k) (s : Sample p q c z) :
    Fintype.card J ≤ k := by
  obtain ⟨W,live,h⟩ := cert
  let f (j : J) : Roots.Domain p := ⟨z j,(s.reg j).off⟩
  rw [← rank s (W := fun i j => W (f i) (f j)) (fun i => live (f i))]
  exact Separation.matrix h f f

/-- Bounds on one specified field level for active arrays with distinct sites. -/
def Bound (c : Space) (k : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (p : I → Space) (q : I → ℝ) (z : J → Space), Function.Injective p →
      (∀ i, q i ≠ 0) → Sample p q c z → Fintype.card J ≤ k (Fintype.card I)

theorem zero_bound (k : ℕ → ℕ) : Bound 0 k ↔ RegularBound k := by
  constructor
  · intro h I J _ _ _ p q z hp hq hz s
    exact h p q z hp hq ⟨hz,fun j => zero_iff.mpr (s j)⟩
  intro h I J _ _ _ p q z hp hq s
  exact h p q z hp hq s.inj (fun j => zero_iff.mp (s.reg j))

theorem all_levels {k : ℕ → ℕ} (h : Roots.Budget k) (c : Space) : Bound c k := by
  intro I J _ _ _ p q z hp hq
  exact count (h p q hp hq)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Level
