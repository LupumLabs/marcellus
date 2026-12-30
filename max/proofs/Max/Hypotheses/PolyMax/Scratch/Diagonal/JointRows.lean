import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointUniversal

/-! # Attach an actual critical position to each retained root

The starting coordinates are the names. Reachability refers to
closure of the regular component through that very root on the
segment to the assigned target. The same assignment works on every
subset, including a subset chosen by inspecting the positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRows

open Electrostatics Level RayChart RayCount RayEnd RayDirection RayZero RaySurface RayAngle
open RayAtlas RayPartition RayIntegral RayReached RayFoldDirections Set MeasureTheory
open JointAssignment JointUniversal

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {n J : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {T U V : Finset Space} {g : Space → Space} {G : Set Space}

structure Placement (p : Fin n → Space) (q : Fin n → ℝ) (a : Plane)
    (U : Finset Space) (g : Space → Space) : Prop where
  good : Good p q (dir a)
  legal : ∀ x ∈ U, g x ∈ Domain p q
  angle : ∀ x ∈ U, bearing p q (g x) = a
  reached : ∀ x ∈ U,
    ((1:unitInterval),g x) ∈ closure (RayTrace.route p q x (field p q (g x)))
  capacity : ∀ V ⊆ U, V.card ≤ 2 * (V.image g).card

theorem restrict (h : Placement p q a U g) (sub : V ⊆ U) : Placement p q a V g :=
  ⟨h.good,fun x hx => h.legal x (sub hx),fun x hx => h.angle x (sub hx),
    fun x hx => h.reached x (sub hx),fun W w => h.capacity W (w.trans sub)⟩

theorem place (serve : Serve p q G J a) (reg : ∀ x ∈ T, Nondegenerate p q x) :
    ∃ U ⊆ T, ∃ g, T.card ≤ n + 2*J + U.card ∧ Placement p q a U g ∧
      ∀ x ∈ U, g x ∉ G := by
  let e := (Fintype.equivFin T).symm
  let w (i) := (e i).val
  have inj : Function.Injective w := Subtype.val_injective.comp e.injective
  have s : Sample p q 0 w := ⟨inj,fun i => zero_iff.mpr (reg _ (e i).property)⟩
  obtain ⟨R,E,f,cost,h,miss,cap⟩ := serve.2 _ w s
  let g := Function.extend w f (fun _ => (0 : Space))
  have eq (i) : g (w i) = f i := inj.extend_apply _ _ i
  have sub : E.image w ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  have trace (i) (hi : i ∈ E) := (fiber s).mpr (h.actual i hi)
  have size := (Fintype.card_coe T).symm.le.trans cost
  refine ⟨_,sub,g,by rw [Finset.card_image_of_injective _ inj]; exact size,
    ⟨serve.1,?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [eq]
    exact (trace i hi).1.1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [eq]
    exact (trace i hi).2
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,hit⟩ := h.hit i hi
    rw [eq]
    exact RayScale.normalized s i ht.1 hit
  · intro V hv
    obtain ⟨D,hd,rfl⟩ := Finset.subset_image_iff.mp hv
    rw [Finset.card_image_of_injective _ inj,Finset.image_image,show g ∘ w = f from funext eq]
    exact cap D hd
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  rw [eq]
  exact miss i hi

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRows
