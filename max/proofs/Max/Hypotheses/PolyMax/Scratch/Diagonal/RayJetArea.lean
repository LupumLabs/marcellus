import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayJet

/-! # Paying for angular multiplicity with a finite list of affine models

The cost is linear in the number of models and independent of all
translations and slopes. Within each model a pointwise choice of the
coefficient vectors is allowed. The rows need not be independent.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayJetArea

open Electrostatics RaySurface RayAtlas RayIntegral RayPanels RayBudget RayRows RayJet
open RayRatio RayWedge Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι κ : Type} [Fintype ι] {n : ℕ}
  {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {T : ι → Scalar}
  {f : Plane → Space} {y : Plane} {B : ℝ} {S : Set Space}

def Cost (T : ι → Scalar) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) (B : ℝ) :=
  ∃ V, Fits T V p q x ∧ ∀ s i, |eval (T s) x| * ‖V i‖ ≤ B * ‖field p q x‖

theorem cap (d : x ∈ Domain p q) (inside : bearing p q x ∈ square) (b : 0 ≤ B)
    {t : ℝ} {v : Space} (ok : |t| * ‖v‖ ≤ B * ‖field p q x‖) :
    ‖output p q x (t • v)‖ ≤ 4 * B := by
  rw [output,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d.2),
    inv_mul_le_iff₀ d.2]
  apply (bounded inside _).trans
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [ok,mul_le_mul_of_nonneg_left (amplitude d inside) b]

abbrev Index (κ ι : Type) := κ × ι × ι × ι

def menu (R : κ → ι → Scalar) (u : Index κ ι) : Test :=
  pairs (readAt (R u.1) u.2.1) u.2.2

theorem selected [Nonempty ι] (d : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (inside : bearing p q (f y) ∈ square) (b : 0 ≤ B) {R : κ → ι → Scalar}
    (h : ∃ k, Cost (R k) p q (f y) B) :
    RaySelect.Pays (menu R) (((Fintype.card ι : ℝ) * (4*B))^2) p q f y := by
  obtain ⟨k,V,fit,ok⟩ := h
  obtain ⟨s,good⟩ := pick fit d
  have live : eval (R k s) (f y) ≠ 0 := (good s).1
  obtain ⟨ij,hij⟩ := pay hf (readAt (R k) s) id _ good
    (fun i => cap d inside b (ok s i)) (RayJet.angular d hf fit live)
  exact ⟨(k,s,ij),hij⟩

def price (n r : ℕ) := 64 * r^5 * RayLines.cost n

theorem estimate [Fintype κ] [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (b : 0 ≤ B) (A : Atlas S)
    (R : κ → ι → Scalar) (ok : ∀ x ∈ S, bearing p q x ∈ square →
      ∃ k, Cost (R k) p q x B) :
    area A (bearing p q) window ≤
      Fintype.card κ * ENNReal.ofReal B ^ 2 * price n (Fintype.card ι) := by
  apply (RaySelect.area_le hp hq mass sub (menu R)
    (sq_nonneg ((Fintype.card ι : ℝ) * (4*B))) A ?_).trans_eq
  · simp only [Index,Fintype.card_prod,price]
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
    push_cast
    ring
  intro j y hy inside
  obtain ⟨hx,_,hf⟩ := represented A j y hy
  exact selected (sub (A.sub j hx)) hf inside b (ok _ (A.sub j hx) inside)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayJetArea
