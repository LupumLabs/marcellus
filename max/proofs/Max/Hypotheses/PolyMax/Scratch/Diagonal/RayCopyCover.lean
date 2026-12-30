import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyReady

/-! # One split and one selected array across a compact set of directions

A finite cover makes both the split strength and the perturbation
neighborhood independent of direction. The implicit branches at the
initial zeroes are chosen once, even if the original sample is only
part of the unbiased fiber.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyCover

open Electrostatics Level Challenge.Record Set Filter Topology RayCopyReady RayCopyOpen
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {D : Set Space}

theorem simultaneous (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (cp : IsCompact D) (live : ∀ d ∈ D, d ≠ 0)
    (i : Fin n) (L : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ w in 𝓝 ((duplicate p i,split q i t),z),
      ∀ d ∈ D, cleared w L d := by
  choose U mem near using fun d : D => common hp hq s (live _ d.property) i L
  obtain ⟨S,cover⟩ := cp.elim_finite_subcover (fun d => interior (U d))
    (fun _ => isOpen_interior) fun d hd => mem_iUnion.mpr
      ⟨⟨d,hd⟩,mem_interior_iff_mem_nhds.mpr (mem ⟨d,hd⟩)⟩
  filter_upwards [(eventually_all_finset S).mpr fun d _ => near d] with t ht
  filter_upwards [(eventually_all_finset S).mpr ht] with w hw d hd
  obtain ⟨a,ha,inside⟩ := mem_iUnion₂.mp (cover hd)
  exact hw a ha d (interior_subset inside)

theorem selected (s : Sample p q 0 z)
    {P : Frame n m → Prop} (near : ∀ᶠ w in 𝓝 ((p,q),z), P w) :
    ∀ᶠ a in 𝓝 (p,q), ∃ y : Fin m → Space, Sample a.1 a.2 0 y ∧ P (a,y) := by
  choose g base cont good using fun j => LevelBranch.branch (s.reg j)
  let data (a : RayExposeExtend.Input n) : LevelBranch.Param (Fin n) := (a.1,a.2,0)
  have ct : Continuous data := by unfold data; fun_prop
  have inj := eventually_injective_family cont (by simpa only [base] using s.inj)
  have ok : ∀ᶠ a in 𝓝 (p,q), Sample a.1 a.2 0 (fun j => g j (data a)) := by
    filter_upwards [ct.continuousAt.eventually (inj.and (eventually_all.mpr good))]
      with a h using ⟨h.1,fun j => (h.2 j).1⟩
  have yield : ContinuousAt (fun a => (a,fun j => g j (data a))) (p,q) :=
    continuousAt_id.prodMk (continuousAt_pi.mpr fun j => (cont j).comp
      (f := data) ct.continuousAt)
  have hold : ∀ᶠ a in 𝓝 (p,q), P (a,fun j => g j (data a)) := by
    apply yield.eventually
    change ∀ᶠ w in 𝓝 ((p,q),fun j => g j (p,q,0)), P w
    simpa only [base] using near
  filter_upwards [ok,hold] with a ha h using ⟨_,ha,h⟩

def Loaded (m L : ℕ) (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ) (D : Set Space) :=
  ∃ y : Fin m → Space, Sample p q 0 y ∧ ∀ d ∈ D, cleared ((p,q),y) L d

theorem nearby (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (cp : IsCompact D) (live : ∀ d ∈ D, d ≠ 0)
    (i : Fin n) (L : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ a in 𝓝 (duplicate p i,split q i t), Loaded m L a.1 a.2 D := by
  filter_upwards [simultaneous hp hq s cp live i L] with t ht
  have old : Sample (duplicate p i) (split q i t) 0 z :=
    ⟨s.inj,fun j => zero_iff.mpr (regular (zero_iff.mp (s.reg j)) i t)⟩
  exact selected old ht

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyCover
