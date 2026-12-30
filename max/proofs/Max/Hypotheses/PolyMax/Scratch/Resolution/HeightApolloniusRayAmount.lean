import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRaySystem

/-! # Adaptive square-law tests on actual critical-ray arrivals

Transversality to the line, including higher-order contact, suffices
at every accessible arrival. The same bound holds for transverse
points where the whole local critical fiber is countable. Neither
the references nor the spatial laws have to be selected before
the sample of arrivals. Denominators here are required to be live.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayAmount

open Electrostatics Diagonal Diagonal.Level Diagonal.RayDirection Diagonal.RayTransverse
open HeightApolloniusRayChart HeightApolloniusRayFiber HeightApolloniusRaySystem
open HeightApolloniusOrientation Filter Topology

set_option autoImplicit false
noncomputable section

variable {n b d m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {z : Fin m → Space}
  {F : Frame n b d} {S : Set Space} {s : Sample p q 0 z}

def price (n b d : ℕ) := HeightApolloniusFormulaPrice.bound n b d (15*n+6)

theorem isolated (ne : c ≠ 0) (iso : ∀ x ∈ S, Isolated p q c x)
    (den : ∀ x ∈ S, Live F x) (laws : ∀ x ∈ S, Law F p x) :
    S.encard ≤ price n b d := by
  obtain ⟨k,nz⟩ := pick ne
  exact HeightApolloniusFormulaPrice.count (cost p q c k) (fun x hx => (iso x hx).1.1.1)
    den laws (fun x hx => isolate (iso x hx) nz)

theorem countable (ne : c ≠ 0) (hit : ∀ x ∈ S, Critical p q c x)
    (tr : ∀ x ∈ S, Transverse p q c x)
    (small : ∀ x ∈ S, ∃ U ∈ 𝓝 x, (U ∩ {y | Critical p q c y}).Countable)
    (den : ∀ x ∈ S, Live F x) (laws : ∀ x ∈ S, Law F p x) :
    S.encard ≤ price n b d := by
  apply isolated (q := q) ne _ den laws
  intro x hx
  obtain ⟨U,near,low⟩ := small x hx
  exact HeightApolloniusRayReach.countable (hit x hx) ne (tr x hx) near low

theorem actual (ne : c ≠ 0) (hit : ∀ x ∈ S, Accessible c s x)
    (tr : ∀ x ∈ S, Transverse p q c x)
    (den : ∀ x ∈ S, Live F x) (laws : ∀ x ∈ S, Law F p x) :
    S.encard ≤ price n b d :=
  isolated (q := q) ne
    (fun x hx => HeightApolloniusRayReach.actual (hit x hx) ne (tr x hx)) den laws

theorem extract (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (ne : c ≠ 0) (ok : ∀ x, Accessible c s x → Transverse p q c x) :
    ∃ P : Finset Space, m ≤ n + 2 * P.card ∧ (∀ x ∈ P, Accessible c s x) ∧
      ∀ T : Finset Space, T ⊆ P → ∀ {b d} (F : Frame n b d),
        (∀ x ∈ T, Live F x) → (∀ x ∈ T, Law F p x) → T.card ≤ price n b d := by
  obtain ⟨P,paid,hit⟩ := RayDirection.count hp hq s ne ok
  refine ⟨P,paid,hit,?_⟩
  intro T sub b d F den laws
  have h := actual (S := (T : Set Space)) (F := F) (s := s) ne
    (fun x hx => hit x (sub hx)) (fun x hx => ok x (hit x (sub hx))) den laws
  simpa using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayAmount
