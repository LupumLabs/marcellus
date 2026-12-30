import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Separate
import Max.Hypotheses.PolyMax.ComplexRoots.Peak

/-! # Counting by distinct limiting roots and a compactness criterion for the converse -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Seed

variable {n B : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {S : Finset (Seed n)}

theorem family (valid : ∀ s ∈ S, Valid p j s) (a : Fin n → ℂ) :
    ∃ g : S → ℂ → Lift.Point n, (∀ s : S, Branch p j a s (g s)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        Function.Injective (fun s : S => lift p s (g s) t) ∧
        ∀ s : S, Simple (Lift.system p (strengths j a t)) (lift p s (g s) t) := by
  choose g h using fun s : S => (valid s s.property).branch a
  refine ⟨g, h, ?_⟩
  have sep : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ s r : S, lift p s (g s) t = lift p r (g r) t →
      s.val = r.val :=
    eventually_all.mpr fun s => eventually_all.mpr fun r =>
      (h s).separate (h r) (valid _ s.property) (valid _ r.property)
  have sol : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ s : S,
      Simple (Lift.system p (strengths j a t)) (lift p s (g s) t) :=
    eventually_all.mpr fun s => (h s).roots (valid _ s.property)
  filter_upwards [sep,sol] with t h₁ h₂
  exact ⟨fun s r e => Subtype.ext (h₁ s r e), h₂⟩

theorem lower (valid : ∀ s ∈ S, Valid p j s) (h : Bounded (Lift.system p) B)
    (ha : a ∈ h.good) : S.card ≤ (h.fiber a).card := by
  classical
  obtain ⟨g, _, he⟩ := family valid a
  obtain ⟨t, inj, sol⟩ := he.exists
  have sub : Finset.univ.image (fun s : S => lift p s (g s) t) ⊆
      h.fiber (strengths j a t) := by
    intro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact h.mem.mpr (sol s)
  have size := (Finset.card_le_card sub).trans (ha _)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at size

/-- Every possible limiting behavior is seen in a chart on the list.
An ultrafilter fixes all choices of subsequences at once. -/
def Covers (p : Fin n → Space) (j : Fin n) (a : Fin n → ℂ) (S : Finset (Seed n)) : Prop :=
  ∀ (u : Ultrafilter ℂ), (u : Filter ℂ) ≤ 𝓝[≠] 0 → ∀ z : ℂ → Lift.Point n,
    (∀ᶠ t in u, Lift.system p (strengths j a t) (z t) = 0) →
    ∃ s ∈ S, Tendsto (fun t => (s.chart.scale p t).encode (z t)) u (𝓝 s.point)

theorem upper (valid : ∀ s ∈ S, Valid p j s) (covers : Covers p j a S)
    (h : Bounded (Lift.system p) B) (ha : a ∈ h.good) :
    (h.fiber a).card ≤ S.card := by
  classical
  by_contra! lt
  obtain ⟨g, branches, _⟩ := family valid a
  let path := strengths j a
  have good : ∀ᶠ t in 𝓝[≠] (0 : ℂ), path t ∈ h.good :=
    (Bounded.generic (h := h) (u := path) (t := 1) (by simpa [path] using ha)
      (pencil_strengths p j a)).filter_mono (nhdsNE_le_cofinite 0)
  let f (t : ℂ) (s : S) := lift p s (g s) t
  have extra (t) : ∃ w : Lift.Point n, path t ∈ h.good →
      Lift.system p (path t) w = 0 ∧ ∀ s : S, w ≠ f t s := by
    by_cases e : path t ∈ h.good
    · have small : (Finset.univ.image (f t)).card < (h.fiber (path t)).card := by
        apply lt_of_le_of_lt Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_coe]
        exact lt.trans_le (e a)
      obtain ⟨w, hw, nw⟩ := Finset.exists_mem_notMem_of_card_lt_card small
      exact ⟨w, fun _ => ⟨(h.mem.mp hw).root,
        fun s eq => nw (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, eq.symm⟩)⟩⟩
    exact ⟨0, fun g => (e g).elim⟩
  choose z hz using extra
  let u := Ultrafilter.of (𝓝[≠] (0 : ℂ))
  have le : (u : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have sol := (good.filter_mono le).mono fun t ht => hz t ht
  obtain ⟨s, hs, lim⟩ := covers u le z (sol.mono fun _ e => e.1)
  let i : S := ⟨s,hs⟩
  have joint := (tendsto_id.mono_right (le.trans nhdsWithin_le_nhds)).prodMk_nhds lim
  have nonzero : ∀ᶠ t : ℂ in u, t ≠ 0 := le self_mem_nhdsWithin
  obtain ⟨t, hu, ⟨root, ne⟩, tn⟩ :=
    ((joint.eventually (branches i).unique).and (sol.and nonzero)).exists
  have eq : g i t = (s.chart.scale p t).encode (z t) :=
    hu (Chart.encoded_root (valid _ hs).weak tn root)
  apply ne i
  unfold f lift
  rw [eq]
  exact ((s.chart.regular p tn).decode_encode _).symm

end Seed

end
end Max.Hypotheses.PolyMax.ComplexDegree
