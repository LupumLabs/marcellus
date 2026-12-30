import Max.Hypotheses.PolyMax.Parabola.Fiber
import Max.Hypotheses.PolyMax.Projective.Marked.Bound
import Max.Hypotheses.PolyMax.Projective.Phase

/-! # Polynomial counts for off-plane Coulomb equilibria at prescribed phase or shared root -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Projective Projective.Moments

variable {n : ℕ} {t c : Fin n → ℝ} {v : ℝ}

theorem outside_count (t c : Fin n → ℝ) :
    (outside t c).encard = 2 * (physical t c).encard := by
  simpa using count t c Set.univ

/-- One real observation replaces the missing fourth equation. -/
theorem phase (ht : Function.Injective t) (nc : ∃ j, c j ≠ 0)
    (off : ∀ j, v ≠ t j) (b : ℝ) :
    {x ∈ outside t c | Phase.value t c (3/2) (quartic x) v = b}.encard ≤
      2 * ((n/2).choose 2 : ℕ∞) := by
  let S := {Q : ℝ[X] | Phase.value t c (3/2) Q v = b}
  refine (count t c S).le.trans ?_
  have sub : physical t c ∩ S ⊆ Phase.fiber t c (3/2) 2 3 (fun _ : Fin 1 => v) (fun _ => b) :=
    fun _ h => ⟨h.1.1,fun _ => h.2⟩
  exact mul_le_mul_right (Set.encard_le_encard sub |>.trans
    (Phase.uniform ht nc (by norm_num) (by decide) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => off) _)) _

/-- A common upper root of the distance quartic and the Cauchy numerator. -/
def Shared (t c : Fin n → ℝ) (Q : ℝ[X]) : Prop :=
  ∃ u : ℂ, 0 < u.im ∧ (Q.map Complex.ofRealHom).eval u = 0 ∧
    (∑ j, (↑(c j / Q.eval (t j) ^ (3/2 : ℝ)) : ℂ) / ((t j : ℂ)-u)) = 0

variable {t c : Fin (n+1) → ℝ}

theorem contact {Q : ℝ[X]} (h : Q ∈ physical t c) (same : Shared t c Q) :
    ∃ u, (Q,u) ∈ Marked.contacts t c (3/2) 2 := by
  obtain ⟨u,pos,root,zero⟩ := same
  obtain ⟨⟨monic,size,hp,rows⟩,_⟩ := h
  exact ⟨u,monic,size,hp,pos,root,zero,fun k hk => rows k (by omega)⟩

theorem shared (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) :
    {x ∈ outside t c | Shared t c (quartic x)}.encard ≤
      4 * ((budget c).choose 2 : ℕ∞) := by
  refine (count t c {Q | Shared t c Q}).le.trans ?_
  have sub : physical t c ∩ {Q | Shared t c Q} ⊆
      Prod.fst '' Marked.contacts t c (3/2) 2 := by
    intro Q h
    obtain ⟨u,hu⟩ := contact h.1 h.2
    exact ⟨(Q,u),hu,rfl⟩
  have le := (Set.encard_le_encard sub).trans ((Set.encard_image_le ..).trans
    (Marked.bound ht nz (by norm_num) _))
  refine le_trans (mul_le_mul_right le _) ?_
  push_cast
  rw [← mul_assoc]
  norm_num

end
end Max.Hypotheses.PolyMax.Parabola
