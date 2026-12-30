import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentZone
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldHard

/-! # Necessary tests at positions missed by the grouped neighborhoods

Every plan and every choice of a nearest site must fail one of
the two comparisons for each unit kernel vector of nonzero cubic.
No nonvanishing field or nondegeneracy hypothesis is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentMiss

open Resolution.SplitScale Resolution.BranchCuspImplicit RayFoldSignal RayNormal
open RaySignedPlan RaySignedList RayMomentSignal RayMomentBase RayMomentZone RaySplit

set_option autoImplicit false
noncomputable section

variable {ι : Type} {n l L b : ℕ} [NeZero n] {π : ι → Plan n l}
  {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {e x : Space} {a : Plan n l}
  {s : Finset (Fin n)}

theorem distance (lay : Layout p x (p i) s) : gap p x = dist x (p i) :=
  le_antisymm (nearest p x i) (Finset.le_inf' _ _ fun k _ => lay.least k)

theorem detected (lay : Layout p x (p i) s)
    (h : Detect p (add q a) x e (gauge p q a x (p i) s) L) : eligible p q a L x := by
  obtain ⟨j,hj⟩ := RayLengths.layout (dist_pos.mp lay.pos) lay.least
  rw [RayFoldHard.unique lay hj] at h
  exact ⟨i,j,e,hj,distance hj,h⟩

theorem failed (out : x ∉ zone p q π L b) (u : ι) (lay : Layout p x (p i) s) :
    ¬ Detect p q x e (gauge p (remain q (π u)) (π u) x (p i) s) L := by
  intro h
  apply out
  apply includes (i := u)
  apply detected (e := e) lay
  rwa [total]

theorem either (out : x ∉ zone p q π L b) (u : ι) (lay : Layout p x (p i) s)
    (axis : Axis p q x e) (live : 0 < cubic p q x e) :
    let S := gauge p (remain q (π u)) (π u) x (p i) s
    2^L * (cubic p q x e * ‖J p q x‖) < 8*‖H p q x‖ * S ∨
      2^L * (gap p x * cubic p q x e) < S := by
  dsimp only
  by_contra! h
  exact failed out u lay ⟨axis,live,h.1,h.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentMiss
