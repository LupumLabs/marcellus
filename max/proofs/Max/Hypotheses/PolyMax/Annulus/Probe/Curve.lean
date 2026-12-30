import Max.Hypotheses.PolyMax.Annulus.Probe.Avoid
import Max.Hypotheses.PolyMax.Annulus.Probe.Normal

/-! # Quantitative avoidance of all triples by a twisted cubic -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset Distance

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {A H : ℝ} {t : ℕ}

def curve (t : ℕ) : Space := !₂[(t:ℝ), (t:ℝ)^2, (t:ℝ)^3]

theorem curve_lower (t : ℕ) : (t:ℝ) ≤ ‖curve t‖ := by
  simpa [curve] using PiLp.norm_apply_le (curve t) 0

theorem curve_upper (big : 8 ≤ H) (cap : (t:ℝ) ≤ H) : ‖curve t‖ ≤ H^4 := by
  have one : 1 ≤ H := by linarith
  have pos : 0 < H := by linarith
  have sq : ‖curve t‖^2 = (t:ℝ)^2 + (t:ℝ)^4 + (t:ℝ)^6 := by
    simp [curve,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq,← pow_mul]
  calc
    _ ≤ H^2 + H^4 + H^6 := by gcongr
    _ ≤ 3*H^6 := by
      linarith [pow_le_pow_right₀ one (show 2 ≤ 6 by decide),
        pow_le_pow_right₀ one (show 4 ≤ 6 by decide)]
    _ ≤ H^2 * H^6 := by gcongr; nlinarith
    _ = _ := by ring

private def coefficients (v : Fin 4 → ℂ) : Fin 10 → ℂ :=
  ![v 0,v 1,v 2,v 3,0,0,0,0,0,0]

private theorem value (v : Fin 4 → ℂ) (t : ℕ) :
    (∑ j, coefficients v j * (t:ℂ)^j.val) = test v (lift (coords (curve t))) := by
  simp [coefficients,Fin.sum_univ_succ,test,curve,lift,coords]
  ring

private theorem cover (s : Finset (Option (Fin n))) (hs : s.card ≤ 3) :
    ∃ u : Fin 3 → Option (Fin n), ∀ i ∈ s, ∃ j, u j = i := by
  let v (i : Fin s.card) := (s.equivFin.symm i).val
  refine ⟨Function.extend (Fin.castLE hs) v (fun _ => none),fun i hi =>
    ⟨Fin.castLE hs (s.equivFin ⟨i,hi⟩),?_⟩⟩
  rw [(Fin.castLE_injective hs).extend_apply]
  simp [v]

/-- Uniform separation of a lifted probe from every old span of size at most three. -/
def Separates (p : Fin n → Space) (H : ℝ) (t : ℕ) : Prop :=
  ∀ s : Finset (Option (Fin n)), s.card ≤ 3 →
    ∃ L : Ambient →ₗ[ℂ] ℂ, (∀ i ∈ s, L (column p i) = 0) ∧
      (∀ x, ‖L x‖ ≤ 4 * ‖x‖) ∧ 1 / H^115 ≤ ‖L (lift (coords (curve t)))‖

theorem choose (p : Fin n → Space) (big : 8 ≤ H) (start : 0 ≤ A)
    (room : A + 1 + 9 * ((n:ℝ)+1)^3 ≤ H) :
    ∃ t : ℕ, A ≤ (t:ℝ) ∧ (t:ℝ) ≤ H ∧ Separates p H t := by
  choose v vanish bound touch using fun u : Fin 3 → Option (Fin n) =>
    normal (column p ∘ u)
  have enough : A + 1 + 9 * (Fintype.card (Fin 3 → Option (Fin n)) : ℝ) ≤ H := by
    simpa [Fintype.card_fun] using room
  have large (u) : ∃ j, H^112 * (1 / H^115) < ‖coefficients (v u) j‖ := by
    obtain ⟨j,hj⟩ := touch u
    refine ⟨j.castLE (by decide),?_⟩
    rw [show coefficients (v u) (j.castLE (by decide)) = v u j by
      fin_cases j <;> rfl,hj,← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by linarith) (by decide)
  obtain ⟨r,hr,cap,sep⟩ := avoid big start enough (fun u => coefficients (v u)) large
  refine ⟨r,hr,cap,fun s hs => ?_⟩
  obtain ⟨u,all⟩ := cover s hs
  refine ⟨test (v u),?_,test_bound (bound u),?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := all i hi
    exact vanish u j
  rw [← value]
  exact (sep u).le

end
end Max.Hypotheses.PolyMax.Annulus.Probe
