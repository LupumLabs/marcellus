import Mhd.Kyp.Hall.Locality.RealWaves
import Mhd.Kyp.Hall.Locality.ModalDefs
import Mhd.Kyp.Hall.Locality.Response

/-!
# Real mode coordinates on the original sites

Every channel transform is orthogonal. Live inputs have exactly the
zero-frequency coordinates removed. No complex conjugacy conditions
are needed on the independent four-dimensional storage blocks.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Waves
noncomputable section

open Matrix Real Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)] (w : Waves m)

def basis (k : Fin 4) : Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
  if k = 0 ∨ k = 2 then Matrix.of w.f else Matrix.of w.g

theorem orthogonal (k : Fin 4) : w.basis k * (w.basis k)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold basis
  split
  · exact w.magnetic i j
  · exact w.velocity i j

def mode (x : State m) (i : Fin (2*m)) : Fin 4 → ℝ :=
  fun k => (w.basis k *ᵥ channel x k) i

def synth (v : Fin (2*m) → Fin 4 → ℝ) : State m :=
  fun (k,j) => ((w.basis k)ᵀ *ᵥ fun i => v i k) j

theorem mode_synth (v : Fin (2*m) → Fin 4 → ℝ) : w.mode (w.synth v) = v := by
  funext i k
  change (w.basis k *ᵥ (w.basis k)ᵀ *ᵥ fun j => v j k) i = _
  rw [mulVec_mulVec,w.orthogonal,one_mulVec]

theorem synth_mode (x : State m) : w.synth (w.mode x) = x := by
  funext ⟨k,j⟩
  change ((w.basis k)ᵀ *ᵥ w.basis k *ᵥ channel x k) j = _
  rw [mulVec_mulVec,_root_.mul_eq_one_comm.mp (w.orthogonal k),one_mulVec]
  rfl

theorem pairing (x y : State m) (k : Fin 4) :
    channel x k ⬝ᵥ channel y k = ∑ i, w.mode x i k * w.mode y i k := by
  change _ = (w.basis k *ᵥ channel x k) ⬝ᵥ (w.basis k *ᵥ channel y k)
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    _root_.mul_eq_one_comm.mp (w.orthogonal k), one_mulVec]

theorem parseval (x y : State m) : x ⬝ᵥ y = ∑ i, w.mode x i ⬝ᵥ w.mode y i := by
  rw [dot_channels]
  simp only [w.pairing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dotProduct,Fin.sum_univ_four]

theorem mode_G (x : State m) (i) : w.mode (G 0 x) i = modeG (w.s i) (w.mode x i) := by
  have act :
      channel (G 0 x) 0 = C (channel x 1) + C (C (channel x 2)) ∧
      channel (G 0 x) 1 = C (channel x 0) ∧
      channel (G 0 x) 2 = C (channel x 3) - C (C (channel x 0)) ∧
      channel (G 0 x) 3 = C (channel x 2) := by
    rw [G_zero]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,d⟩ := act
  funext k
  fin_cases k <;> simp [mode,modeG,basis,mulVec,Matrix.cons_val,a,b,c,d,dotProduct_add,
    dotProduct_sub,w.magnetic_C,w.velocity_C,Fin.ext_iff] <;> ring

private theorem killed (hm : 3 ≤ m) {v u : Field m} (h : Balanced v) (hz : C u = 0) :
    u ⬝ᵥ v = 0 := by
  have mp : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
  have hr : 0 < sin (π/m) :=
    sin_pos_of_pos_of_lt_pi (div_pos pi_pos (zero_lt_one.trans mp)) (div_lt_self pi_pos mp)
  obtain ⟨Z,g⟩ := green_exists hr (fun _ => poincare hm)
  have e := C_skew u (C (Z v))
  simpa [g.solve h,hz] using e

theorem live_iff (hm : 3 ≤ m) (x : State m) :
    Live x ↔ ∀ i, w.s i = 0 → w.mode x i = 0 := by
  constructor
  · intro hx i hi
    funext k
    apply killed hm (balanced_channel hx k)
    simp only [basis]
    split
    · exact (w.forward i).trans (by simp [hi])
    · exact (w.backward i).trans (by simp [hi])
  intro hx b
  rw [w.parseval]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : w.s i = 0
  · rw [hx i hi,dotProduct_zero]
  suffices w.mode (mask b) i = 0 by rw [this,zero_dotProduct]
  have az (v : Field m) (k : Fin 4) : C v ⬝ᵥ channel (mask b) k = 0 := by
    obtain ⟨j,p⟩ := b
    by_cases hk : k = j
    · subst k
      simpa [channel,mask,block,dotProduct,mul_ite] using balanced_centered_difference v p
    simp [channel,mask,block,hk,dotProduct]
  funext k
  have h := az (w.g i) k
  have h' := az (w.f i) k
  rw [w.backward,smul_dotProduct,smul_eq_mul] at h
  rw [w.forward,smul_dotProduct,smul_eq_mul] at h'
  simp only [mode,basis,mulVec,Pi.zero_apply]
  split
  · exact (mul_eq_zero.mp h).resolve_left hi
  · exact (mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr hi)

def analyze : State m →ₗ[ℝ] (Fin (2*m) → Fin 4 → ℝ) where
  toFun := w.mode
  map_add' x y := by
    funext i k
    change (w.basis k *ᵥ (channel x k + channel y k)) i = _
    rw [mulVec_add]
    rfl
  map_smul' a x := by
    funext i k
    change (w.basis k *ᵥ (a • channel x k)) i = _
    rw [mulVec_smul]
    rfl

def assemble : (Fin (2*m) → Fin 4 → ℝ) →ₗ[ℝ] State m where
  toFun := w.synth
  map_add' x y := by
    funext ⟨k,i⟩
    change ((w.basis k)ᵀ *ᵥ ((fun j => x j k) + fun j => y j k)) i = _
    rw [mulVec_add]
    rfl
  map_smul' a x := by
    funext ⟨k,i⟩
    change ((w.basis k)ᵀ *ᵥ (a • fun j => x j k)) i = _
    rw [mulVec_smul]
    rfl

/-- Keep the output separate so the identity also applies to storage
that mixes frequencies. -/
def residual (s l : ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  -(x 0)^2 - (x 1)^2 + 7/5*((x 2)^2 + (x 3)^2) + 4*l*(y ⬝ᵥ modeG s x) -
    15/4 * ((y 2 - 6/5*x 2)^2 + (y 3 - 6/5*x 3)^2)

theorem performance_sum (B : Storage m) (l : ℝ) (x : State m) :
    performance 0 l B x = ∑ i, residual (w.s i) l (w.mode x i) (w.mode (B *ᵥ x) i) := by
  let y := B *ᵥ x - (6/5:ℝ) • x
  have hy : w.mode y = w.mode (B *ᵥ x) - (6/5:ℝ) • w.mode x :=
    (map_sub w.analyze _ _).trans (by rw [map_smul]; rfl)
  have e : performance 0 l B x =
      -energy x 0 - energy x 1 + 7/5*(energy x 2 + energy x 3) +
      4*l*((B *ᵥ x) ⬝ᵥ G 0 x) - 15/4*(energy y 2 + energy y 3) := by
    simp only [performance, supply,energy,channel,dotProduct,y,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [e,w.parseval]
  simp only [energy,w.pairing,w.mode_G,hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    residual,sq]

end
end Mhd.Kyp.Hall.Model.Cycle.Waves
