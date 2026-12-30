import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Dense
import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Polynomial
import Max.Hypotheses.PolyMax.ComplexRoots.Peak

/-! # Transfer of a simple-root budget from general to arbitrary sites -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

variable {n B : ℕ}

private def ray (p v : Fin n → Space) (a : Fin n → ℂ) (t : ℂ) : Frame n :=
  ⟨fun _ => 1,fun i => embed (p i) + t • embed (v i),a,fun _ => 1⟩

private theorem polynomial (p v : Fin n → Space) (a : Fin n → ℂ) :
    Pencil (fun t => (ray p v a t).system) := by
  apply Frame.pencil _ (fun _ => CPoly.const _) _ (fun _ => CPoly.const _) (fun _ => CPoly.const _)
  intro i j
  exact (CPoly.const _).add ((CPoly.coord none).mul (CPoly.const _))

private theorem real_ray (p v : Fin n → Space) (a : Fin n → ℂ) (s : ℝ) :
    (ray p v a s).system = Lift.system (p + s • v) a := by
  have delta (x : V) (i : Fin n) :
      (ray p v a s).delta x i = x - embed ((p + s • v) i) := by
    ext j
    simp [Frame.delta,ray,embed]
  funext z l
  cases l with
  | inl j =>
    simp only [Frame.system,pack,Sum.elim_inl,Frame.force,delta,Finset.sum_apply,
      Lift.system,Pi.smul_apply,smul_eq_mul]
    rfl
  | inr i =>
    simp only [Frame.system,pack,Sum.elim_inr,delta,Lift.system,quad_eq]
    rfl

/-- Choose one direction simultaneously good at every positive integer.
Only finitely many parameters can lose the given simple solutions. -/
private theorem direction (p : Fin n → Space) :
    ∃ v, ∀ k : ℕ, General (p + ((k:ℝ)+1) • v) := by
  let f (k : ℕ) : (Fin n → Space) ≃ₜ (Fin n → Space) :=
    (Homeomorph.smulOfNeZero ((k:ℝ)+1) (by positivity)).trans (Homeomorph.addLeft p)
  let S (k : ℕ) := f k ⁻¹' {a | General a}
  have op (k) : IsOpen (S k) := open_general.preimage (f k).continuous
  have dense (k) : Dense (S k) := dense_general.preimage (f k).isOpenMap
  obtain ⟨v,hv⟩ := (dense_iInter_of_isOpen op dense).nonempty
  exact ⟨v,Set.mem_iInter.mp hv⟩

/-- No genericity is imposed on the original strengths or sites.
Singular solutions are not counted. -/
theorem transfer (all : ∀ w : Fin n → Space, General w → Bounded (Lift.system w) B)
    (p : Fin n → Space) : Bounded (Lift.system p) B := by
  classical
  intro a S roots
  obtain ⟨v,hv⟩ := direction p
  have base (j : S) : Simple (ray p v a 0).system j.val := by
    simpa using (show Simple (ray p v a (↑(0:ℝ))).system j.val by
      rw [real_ray]; simpa using roots _ j.property)
  have co := continuation (polynomial p v a) Subtype.val_injective base
  have inj : Function.Injective (fun k : ℕ => (((k:ℝ)+1 : ℝ) : ℂ)) := by
    intro i j h
    simpa using h
  obtain ⟨k,g,uniq,valid⟩ := (inj.tendsto_cofinite.eventually co).exists
  simp only [real_ray] at valid
  have fin := all _ (hv k) a (Finset.univ.image g) (by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact valid j)
  simpa only [Finset.card_image_of_injective _ uniq,Finset.card_univ,Fintype.card_coe] using fin

end
end Max.Hypotheses.PolyMax.ComplexDegree
