import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyCover

/-! # Surviving incidences and distinct event positions

The same old sample applies to all directions. Its initial components
remain in compact spatial sets where every prescribed fold and support
test fails. A transverse direction gives the factor two bound on distinct
positions. These positions are reached also from the complete unbiased
fiber of the perturbed data, regardless of labeling.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyPath

open Electrostatics Level LevelPeak RayDirection RayChart RayEnd RayZero RayCount
open RayCopyCount RayCopyReady RayCopyCover RayCopyOutside Set

set_option autoImplicit false
noncomputable section

variable {n m r L : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {z : Fin m → Space} {w : Fin r → Space} {D : Set Space} {d x : Space}

theorem paths (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Loaded m L p q D) :
    ∃ y : Fin m → Space, ∃ s : Sample p q 0 y,
      ∀ d ∈ D, d ≠ 0 → ∃ R > 0, ∃ K : Set Space, IsCompact K ∧
        Miss L p q K ∧ Confined (sample d R s) K ∧
        m ≤ n + (events (path d R) (sample d R s)).card ∧
        (Good p q d → ∃ P : Finset Space,
          (events (path d R) (sample d R s)).card ≤ 2 * P.card ∧
          ∀ x ∈ P, x ∈ K ∧ Accessible d s x) := by
  obtain ⟨y,s,all⟩ := h
  refine ⟨y,s,?_⟩
  intro d hd live
  obtain ⟨R,pos,K,cp,stock,miss⟩ := all d hd
  have stay := RayCopyTrap.ray live pos cp s stock.safe
  refine ⟨R,pos,K,cp,miss,stay,?_,distinct live pos s stay stock.last⟩
  exact incidence hp hq (line live pos).cont (RayDirection.live live pos)
    (sample d R s) stay (by rw [final]; exact stock.last)

theorem enlarge {s : Sample p q 0 z} (e : Exact p q 0 w) (h : Accessible d s x) :
    Accessible d e.toSample x := by
  obtain ⟨R,pos,j,t,inside,hit⟩ := h
  obtain ⟨i,eq⟩ := e.all _ (s.reg j).off (s.reg j).value
  have id : starts (path d R) (sample d R e.toSample) i =
      starts (path d R) (sample d R s) j := Subtype.ext (Prod.ext rfl eq)
  exact ⟨R,pos,i,t,inside,id.symm ▸ hit⟩

theorem positions (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Loaded m L p q D) (e : Exact p q 0 w) (hd : d ∈ D) (live : d ≠ 0)
    (ok : Good p q d) :
    ∃ P : Finset Space, m ≤ n + 2 * P.card ∧ ∀ x ∈ P, Accessible d e.toSample x ∧
      ∀ k ≤ L, ∀ b C, x ∉ RayFoldLoss.paid p q k b C := by
  obtain ⟨y,s,all⟩ := paths hp hq h
  obtain ⟨R,_,K,_,miss,_,count,lost⟩ := all d hd live
  obtain ⟨P,le,hit⟩ := lost ok
  refine ⟨P,count.trans (Nat.add_le_add_left le _),?_⟩
  intro x hx
  exact ⟨enlarge e (hit x hx).2,fun k hk b C => miss k hk b C (hit x hx).1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyPath
