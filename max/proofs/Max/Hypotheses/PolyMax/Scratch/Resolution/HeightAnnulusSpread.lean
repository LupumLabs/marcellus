import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusStretch
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBands

/-! # Uniform payment for a fixed split

For each of the first three balances the occupied radii have ratio
at most 2^(2(L+48)). The inequalities need no real logarithms or
cube roots. Only the fourth alternative uses the Laurent argument,
which tests all its occupied radii together.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSpread

open HeightAnnulusCases HeightAnnulusSplit HeightAnnulusStretch HeightAnnulusBands
open Electrostatics SplitScale LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} {r s M F S : ℝ}

theorem ratio (le : tol L * (tol L * r) ≤ s) : r ≤ 2^(2*depth L)*s := by
  rw [tol,inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)] at le
  rwa [mul_comm 2 (depth L),pow_mul,sq,mul_assoc]

theorem middle (pr : 0 < r) (ps : 0 < s) (sp : 0 < S)
    (a : tol L * S ≤ M / r^3) (b : tol L * (M / s^3) ≤ S) :
    r ≤ 2^(2*depth L)*s := by
  rcases le_or_gt r s with le|gt
  · exact le.trans (le_mul_of_one_le_left ps.le (one_le_pow₀ (by norm_num)))
  have tp := positive L
  rw [le_div_iff₀ (by positivity)] at a
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  apply ratio
  apply le_of_mul_le_mul_left _ (show 0 < S*s^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left a tp.le,b,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ps.le gt.le 2)
      (show 0 ≤ S*tol L*tol L*r by positivity)]

theorem inner (pr : 0 < r) (ps : 0 < s) (mp : 0 < M/r^3)
    (a : tol L * (M/s^3)*s ≤ F) (b : F ≤ 2*(M/r^3)*r) :
    r ≤ 2^(2*depth L)*s := by
  have pos : 0 < M := by simpa using (lt_div_iff₀ (by positivity : 0 < r^3)).mp mp
  have t := a.trans b
  field_simp at t
  have sq : tol L * r^2 ≤ 2*s^2 := by
    linarith only [t]
  have tp := positive L
  have ts : tol L ≤ 1 := by linarith only [tp,tiny L]
  have le : tol L*r ≤ s := by
    apply (sq_le_sq₀ (by positivity) ps.le).mp
    linarith only [mul_le_mul_of_nonneg_left sq tp.le,
      mul_le_mul_of_nonneg_right (tiny L) (sq_nonneg s),sq_nonneg s]
  exact ratio ((mul_le_of_le_one_left (by positivity) ts).trans le)

theorem outer (ps : 0 < s) (sp : 0 < S)
    (a : tol L*S*r ≤ F) (b : F ≤ 2048*S*s) : r ≤ 2^(2*depth L)*s := by
  apply ratio
  apply le_of_mul_le_mul_left _ sp
  linarith only [mul_le_mul_of_nonneg_left (a.trans b) (positive L).le,
    mul_le_mul_of_nonneg_right (tiny L) (mul_pos sp ps).le,mul_pos sp ps]

variable {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {A : Finset (Fin n)} {T : Finset Space}

def casesAt (A : Finset (Fin n)) (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (L : ℕ) : Fin 4 → Space → Prop := fun i x =>
  let I := mass A q / dist x c^3
  let S := farSlope A p q c
  let F := ‖force A p q c‖
  let r := dist x c
  ![0 < I ∧ tol L * I * r ≤ F ∧ F ≤ 2 * I * r,
    0 < S ∧ tol L * S ≤ I ∧ tol L * I ≤ S,
    0 < S ∧ tol L * S * r ≤ F ∧ F ≤ 2048 * S * r,
    Long A p q c L x] i

theorem fixed [NeZero n] (roots : ∀ x ∈ T, Equilibrium p q x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^K * |relative p q x|) (boxes : Boxes p L K T)
    (same : ∀ x ∈ T, gap p x = dist x c)
    (separated : ∀ x ∈ T, Split A p c x (tol L))
    (test : ∀ x ∈ T, Balance L (mass A q / dist x c^3) (farSlope A p q c)
      ‖linear A p q c‖ ‖force A p q c‖ (dist x c)) :
    T.card ≤ 4 * short L K := by
  have pos (x) (hx : x ∈ T) := (separated x hx).pos
  have hit (x) (hx : x ∈ T) : ∃ i, casesAt A p q c L i x := by
    rcases test x hx with a|a|a|a
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
    · exact ⟨2,a⟩
    exact ⟨3,a⟩
  rw [← Fintype.card_fin 4]
  apply cover _ hit
  intro i U sub h
  have cheap (spread : ∀ x ∈ U, ∀ y ∈ U, dist x c ≤ 2^(2*depth L)*dist y c) :
      U.card ≤ short L K :=
    bands (boxes.mono sub) (fun x hx => same x (sub hx)) (fun x hx => pos x (sub hx)) spread
  fin_cases i
  · apply cheap
    intro x hx y hy
    exact inner (pos x (sub hx)) (pos y (sub hy)) (h x hx).1 (h y hy).2.1 (h x hx).2.2
  · apply cheap
    intro x hx y hy
    exact middle (pos x (sub hx)) (pos y (sub hy)) (h x hx).1 (h x hx).2.1 (h y hy).2.2
  · apply cheap
    intro x hx y hy
    exact outer (pos y (sub hy)) (h x hx).1 (h x hx).2.1 (h y hy).2.2
  have bd := HeightAnnulusStretch.count (fun x hx => separated x (sub hx)) h
    (fun x hx => roots x (sub hx)) (fun x hx => low x (sub hx))
  apply bd.trans
  unfold short grid HeightAnnulusBands.price
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSpread
