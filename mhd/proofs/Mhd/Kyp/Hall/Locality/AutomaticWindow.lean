import Mhd.Kyp.Hall.Locality.Construction
import Mhd.Kyp.Hall.Locality.ModalDefs
import Mhd.Kyp.Hall.Locality.RayleighWindow

/-!
# Automatic open storage bounds

On a compressed eigenvector skew exchange vanishes. The penalty on the
last two channels then bounds the eigenvalue around 6/5. Leakage out
of the live subspace can only increase that penalty.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

namespace Window

private theorem scalar {X Y b : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : 0 < X+Y)
    (h : 0 ≤ -X+7/5*Y-15/4*(b-6/5)^2*Y) : (b-6/5)^2 ≤ 28/75 := by
  have hY : 0 < Y := by
    rcases hy.eq_or_lt with he|he
    · rw [← he] at hp h
      linarith
    exact he
  apply le_of_mul_le_mul_right _ hY
  linarith only [hx,h]

theorem mode {s l : ℝ} {U : Matrix (Fin 4) (Fin 4) ℝ} (hs : U.IsSymm)
    (hw : ∀ x, 0 ≤ modePerformance s l U x) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    1/2*(x ⬝ᵥ x) < x ⬝ᵥ (U *ᵥ x) ∧ x ⬝ᵥ (U *ᵥ x) < 2*(x ⬝ᵥ x) := by
  apply bounds (V := ⊤) (B := U) _ _ (show x ∈ (⊤ : Submodule ℝ (Fin 4 → ℝ)) by simp) hx
  · intro a b _ _
    rw [dotProduct_mulVec,← mulVec_transpose,hs.eq]
  intro v _ hn b he
  have hU : U *ᵥ v = b • v := by
    ext i
    simpa using he (Pi.single i 1) (by simp)
  have hz : v ⬝ᵥ modeG s v = 0 := by
    simp [modeG,Matrix.cons_val,dotProduct,Fin.sum_univ_four]
    ring
  have h := hw v
  rw [modePerformance,hU,smul_dotProduct,hz] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  apply scalar (X := (v 0)^2+(v 1)^2) (Y := (v 2)^2+(v 3)^2) (by positivity) (by positivity)
  · have e := positive hn
    rw [dotProduct,Fin.sum_univ_four] at e
    linarith only [e]
  linarith only [h]

variable {m : ℕ}

private def charged (x : State m) : State m :=
  fun (k,i) => if k = 2 ∨ k = 3 then x (k,i) else 0

private theorem charged_live {x : State m} (hx : Live x) : Live (charged x) := by
  apply live_of_channels
  intro k
  by_cases hk : k = 2 ∨ k = 3
  · rw [show channel (charged x) k = channel x k by ext i; simp [channel,charged,hk]]
    exact balanced_channel hx k
  intro p
  simp [channel,charged,hk]

variable [NeZero (2*m)] {B : Storage m} {c l : ℝ}

theorem generator_live (c : ℝ) (x : State m) : Live (G c x) := by
  let f := channel x
  let a (k : Fin 4) : Field m := fun i => coefficient c i * C (f k) i
  have h : ∀ k, ∃ u, channel (G c x) k = C u := by
    intro k
    fin_cases k
    · exact ⟨f 1+a 2,by ext i; simp [G,channel,H,C,f,a]; ring⟩
    · exact ⟨f 0,rfl⟩
    · exact ⟨f 3-a 0,by ext i; simp [G,channel,H,C,f,a,Matrix.cons_val]; ring⟩
    exact ⟨f 2,rfl⟩
  apply live_of_channels
  intro k
  obtain ⟨u,hu⟩ := h k
  rw [hu]
  exact balanced_centered_difference _

theorem compressed (hw : Weak c l B) {x : State m} (hx : Live x) (hn : x ≠ 0)
    {b : ℝ} (he : ∀ y, Live y → (B *ᵥ x) ⬝ᵥ y = b*(x ⬝ᵥ y)) :
    (b-6/5)^2 ≤ 28/75 := by
  let X := energy x 0 + energy x 1
  let Y := energy x 2 + energy x 3
  have en (i) : 0 ≤ energy x i := by
    unfold energy dotProduct
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg (channel x i j)
  have hp : 0 < X+Y := by
    have h := positive hn
    rw [dot_channels,add_assoc (channel x 0 ⬝ᵥ channel x 0 + _)] at h
    exact h
  have ha : x ⬝ᵥ charged x = Y := by
    rw [dot_channels]
    simp [Y,energy,charged,channel,dotProduct]
  have hb : charged x ⬝ᵥ charged x = Y := by
    rw [dot_channels]
    simp [Y,energy,charged,channel,dotProduct]
  have h := square_bound x (B *ᵥ x) (charged x) (by intro i; simp [charged]) (15/2*(b-6/5))
  rw [sub_dotProduct,smul_dotProduct,he _ (charged_live hx),ha,hb,smul_eq_mul] at h
  have ht := hw x hx
  rw [performance,supply_energy,he _ (generator_live c x),generator_orthogonal] at ht
  apply scalar (add_nonneg (en 0) (en 1)) (add_nonneg (en 2) (en 3)) hp
  unfold Y at h
  linarith only [h,ht]

theorem physical (hw : Weak c l B) (hs : LiveSymm B)
    (x : State m) (hx : Live x) (hn : x ≠ 0) :
    1/2*(x ⬝ᵥ x) < x ⬝ᵥ (B *ᵥ x) ∧ x ⬝ᵥ (B *ᵥ x) < 2*(x ⬝ᵥ x) :=
  bounds (V := liveSpace m) hs (fun _ hx hn _ he => compressed hw hx hn he) hx hn

end Window

/-- Under weak performance at any contrast and rate, admissibility only
requires preservation and symmetry on the live subspace. -/
theorem Weak.admissible_iff {m : ℕ} [NeZero (2*m)] {B : Storage m} {c l : ℝ}
    (hw : Weak c l B) : Admissible B ↔ Preserves B ∧ LiveSymm B :=
  ⟨fun h => ⟨h.preserves,h.symmetric⟩,fun ⟨hp,hs⟩ => ⟨hp,hs,Window.physical hw hs⟩⟩

end
end Mhd.Kyp.Hall.Model.Cycle
