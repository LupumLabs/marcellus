import Max.Hypotheses.PolyMax.Scratch.Diagonal.Barrier
import Max.Hypotheses.PolyMax.Scratch.Diagonal.BarrierMaps

/-! # Exact slice rank on the full observation domain

A single finite set of distinct physical observations forces exact
slice rank at least 2^n for the path product of two fully cleared
secant determinants. Restrict the outer legs to the row sample and
the middle leg to the column sample of the same nonsingular minor.
Inverse transformations on the outer legs recover the unit diagonal.

Both the all-observation identity and the chosen mixed multiplier are
essential hypotheses of this test. It imposes no restriction on the
accuracy of other approximations or on the rank on root arrays alone.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.BarrierTensor

open Finset Slices Barrier
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Space} {q : I → ℝ}

def chain (p : I → Space) (q : I → ℝ) (x : J → Roots.Domain p) : Tensor.Cube J :=
  fun i j k => joint p q (x i) (x j) * joint p q (x j) (x k)

theorem exchange (p : I → Space) (q : I → ℝ) (x y : Roots.Domain p) :
    joint p q x y = joint p q y x := by
  unfold joint
  rw [← SignedKernel.physical_eq,← SignedKernel.physical_eq,SignedKernel.exchange]

theorem witness (inj : Function.Injective p) (active : ∃ i, q i ≠ 0) :
    ∃ S : Finset (Roots.Domain p), ∀ r : ℕ,
      Has r (chain p q (fun x : S => x.val)) → 2^Fintype.card I ≤ r := by
  classical
  obtain ⟨j,hj⟩ := active
  obtain ⟨z,w,nz⟩ := Barrier.witness inj hj
  let S := univ.image z ∪ univ.image w
  let left (s : Finset I) : S := ⟨z s,mem_union_left _ (mem_image_of_mem z (mem_univ s))⟩
  let right (s : Finset I) : S := ⟨w s,mem_union_right _ (mem_image_of_mem w (mem_univ s))⟩
  refine ⟨S,fun r h => ?_⟩
  have sub := BarrierMaps.sample left right left h
  let A := Matrix.of fun s u => joint p q (z s) (w u)
  have path : Has r (BarrierMaps.path A A) := by
    have e : BarrierMaps.path A A =
        fun i j k => joint p q (z i) (w j) * joint p q (w j) (z k) := by
      funext i j k
      exact congrArg (joint p q (z i) (w j) * ·) (exchange p q (z k) (w j))
    rw [e]
    exact sub
  simpa only [Fintype.card_finset] using BarrierMaps.exact_path nz nz path

theorem lower (inj : Function.Injective p) (active : ∃ i, q i ≠ 0) {r : ℕ}
    (all : ∀ S : Finset (Roots.Domain p), Has r (chain p q (fun x : S => x.val))) :
    2^Fintype.card I ≤ r := by
  obtain ⟨S,h⟩ := witness inj active
  exact h _ (all S)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.BarrierTensor
