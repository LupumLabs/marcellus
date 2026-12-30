import Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceAdd
import Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceRoots

/-! # Paying the cheapest separation cost on each tensor block

The three possible flattenings have different one-index domains but
share a label type. A block may have a cheap decomposition in only one
orientation. In particular a product A(i,j) B(j,k) only needs one cheap
edge, and its other edge may be completely arbitrary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.CutBlocks

open Finset Separation Projector Tensor Slices SliceAdd

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {T : Cube I} {r s t : ℕ} {A B : I → I → ℝ}

/-- Pay for the last leg. -/
theorem last (h : Fits r (fun k (p : I × I) => T p.1 p.2 k)) : Has r T := by
  obtain ⟨d,le,u,v,e⟩ := h
  have eq : T = fun i j k => ∑ a, v (i,j) a * u k a := by
    funext i j k
    exact (e k (i,j)).trans (sum_congr rfl fun _ _ => mul_comm ..)
  rw [eq]
  exact right (SliceAdd.family (fun a k => u k a) (fun a i j => v (i,j) a))
    ((size _).trans le)

theorem head (h : Fits r (fun i (p : I × I) => T i p.1 p.2)) : Has r T := by
  obtain ⟨d,le,u,v,e⟩ := h
  have eq : T = rotate (fun i j k => ∑ a, v (i,j) a * u k a) := by
    funext i j k
    exact (e i (j,k)).trans (sum_congr rfl fun _ _ => mul_comm ..)
  rw [eq]
  exact left (SliceAdd.family (fun a k => u k a) (fun a i j => v (i,j) a))
    ((size _).trans le)

theorem center (h : Fits r (fun j (p : I × I) => T p.2 j p.1)) : Has r T := by
  obtain ⟨d,le,u,v,e⟩ := h
  have eq : T = rotate (rotate (fun i j k => ∑ a, v (i,j) a * u k a)) := by
    funext i j k
    exact (e j (k,i)).trans (sum_congr rfl fun _ _ => mul_comm ..)
  rw [eq]
  exact middle (SliceAdd.family (fun a k => u k a) (fun a i j => v (i,j) a))
    ((size _).trans le)

def path (A B : I → I → ℝ) : Cube I := fun i j k => A i j * B j k

theorem forward (h : Fits r A) (B : I → I → ℝ) : Has r (path A B) := by
  apply head
  obtain ⟨d,le,u,v,e⟩ := h
  refine ⟨d,le,u,fun p a => v p.1 a * B p.1 p.2,fun i p => ?_⟩
  change A i p.1 * B p.1 p.2 = ∑ a, u i a * (v p.1 a * B p.1 p.2)
  rw [e,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc ..

theorem backward (A : I → I → ℝ) (h : Fits r B) : Has r (path A B) := by
  apply last
  obtain ⟨d,le,u,v,e⟩ := h
  refine ⟨d,le,v,fun p a => A p.1 p.2 * u p.2 a,fun k p => ?_⟩
  change A p.1 p.2 * B p.2 k = ∑ a, v k a * (A p.1 p.2 * u p.2 a)
  rw [e,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem choose (f : Fits r A) (g : Fits s B)
    (m : Fits t (fun j (p : I × I) => A p.2 j * B j p.1)) :
    Has (min r (min s t)) (path A B) := by
  rcases le_total r (min s t) with h|h
  · rw [min_eq_left h]
    exact forward f B
  rw [min_eq_right h]
  rcases le_total s t with e|e
  · rw [min_eq_left e]
    exact backward A g
  rw [min_eq_right e]
  exact center m

variable [Fintype I]

theorem adaptive (blocks : Finset J) (A B : J → I → I → ℝ) (r s t : J → ℕ)
    (f : ∀ j ∈ blocks, Fits (r j) (A j)) (g : ∀ j ∈ blocks, Fits (s j) (B j))
    (m : ∀ j ∈ blocks, Fits (t j) (fun i (p : I × I) => A j p.2 i * B j i p.1)) :
    Has (∑ j ∈ blocks, min (r j) (min (s j) (t j))) (∑ j ∈ blocks, path (A j) (B j)) :=
  combine _ _ _ fun j hj => choose (f j hj) (g j hj) (m j hj)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.CutBlocks
