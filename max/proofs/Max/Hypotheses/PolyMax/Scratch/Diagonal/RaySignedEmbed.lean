import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedError

/-! # Keeping the original anchors after introducing new labels

Unused positions carry zero charge before the transport plan is applied.
They need not be separated from one another, or from an old site.
The equality is for the entire totalized field and hence all derivatives.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedEmbed

open Electrostatics RaySignedPlan RaySignedError
set_option autoImplicit false
noncomputable section

variable {n m l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {x : Space} {r δ : ℝ}

structure Extends (f : Fin n → Fin m) (p : Fin n → Space) (q : Fin n → ℝ)
    (P : Fin m → Space) (Q : Fin m → ℝ) : Prop where
  inj : Function.Injective f
  sites : ∀ i, P (f i) = p i
  charges : ∀ i, Q (f i) = q i
  zero : ∀ i ∉ Set.range f, Q i = 0

variable {f : Fin n → Fin m}

theorem same (h : Extends f p q P Q) : field P Q = field p q := by
  funext y
  symm
  apply Fintype.sum_of_injective f h.inj
  · intro i hi
    simp [weight,h.zero i hi]
  intro i
  simp only [weight,h.sites i,h.charges i]

theorem cap (h : Extends f p q P Q) (rp : 0 < r) (gap : ∀ i, r ≤ dist x (P i))
    (T : Plan m l) :
    ‖field P (add Q T) x - field p q x‖ ≤ 8 * moment P T / r^3 ∧
    ‖fderiv ℝ (field P (add Q T)) x - fderiv ℝ (field p q) x‖ ≤ 24 * moment P T / r^4 := by
  rw [← same h]
  have off (i) := dist_pos.mp (rp.trans_le (gap i))
  have le := absolute rp gap T
  refine ⟨(force off Q T).trans ((mul_le_mul_of_nonneg_left le (by norm_num)).trans_eq
    (mul_div_assoc ..).symm),?_⟩
  apply (le_div_iff₀ rp).mpr ((operator rp gap Q T).trans
    (mul_le_mul_of_nonneg_left le (by norm_num))) |>.trans_eq
  field_simp

theorem small (rp : 0 < r) (dp : 0 < δ) :
    ∃ t > 0, ∀ (m l : ℕ) (P : Fin m → Space) (Q : Fin m → ℝ) (T : Plan m l)
      (f : Fin n → Fin m) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space),
      Extends f p q P Q → (∀ i, r ≤ dist x (P i)) → moment P T < t →
      ‖field P (add Q T) x - field p q x‖ < δ ∧
      ‖fderiv ℝ (field P (add Q T)) x - fderiv ℝ (field p q) x‖ < δ := by
  refine ⟨min (δ * r^3/8) (δ * r^4/24),by positivity,?_⟩
  intro m l P Q T f p q x h gap size
  obtain ⟨a,b⟩ := cap h rp gap T
  obtain ⟨u,v⟩ := lt_min_iff.mp size
  exact ⟨a.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith only [u])),
    b.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith only [v]))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedEmbed
