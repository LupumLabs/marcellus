import Navier.Analysis.HallStencilLive

/-!
# Reading the four amplitudes of a physical Hall field

The storage symbol and the skew generator act on real Fourier readouts
of arbitrary inputs. At speed zero the same identities prove preservation
of both deleted parity sums.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix
open scoped Polynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {s : ℝ} {a b : ZMod n → ℝ}

@[ext] structure Amplitudes where
  x : ℝ
  v : ℝ
  y : ℝ
  w : ℝ

def readout (a b : ZMod n → ℝ) (X : Site n → ℝ) : Amplitudes :=
  ⟨a ⬝ᵥ field X 0, b ⬝ᵥ field X 1, a ⬝ᵥ field X 2, b ⬝ᵥ field X 3⟩

def Amplitudes.store (q : Amplitudes) (c u z f : ℝ) : Amplitudes :=
  ⟨6 / 5 * q.x + c * q.v + u * q.y, 6 / 5 * q.v + c * q.x + z * q.w,
   6 / 5 * q.y + u * q.x + f * q.w, 6 / 5 * q.w + z * q.v + f * q.y⟩

def Amplitudes.skew (q : Amplitudes) (s : ℝ) : Amplitudes :=
  ⟨s * q.v - s ^ 2 * q.y, -s * q.x, s ^ 2 * q.x + s * q.w, -s * q.y⟩

theorem mode_dot (a b : ZMod n → ℝ) (x v y w : ℝ) (X : Site n → ℝ) :
    mode a b x v y w ⬝ᵥ X = x * (readout a b X).x + v * (readout a b X).v +
      y * (readout a b X).y + w * (readout a b X).w := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, mode, readout, field,
    Finset.mul_sum, mul_assoc]

theorem Waves.readout_ambient (h : Waves s a b) (c u z f : ℝ[X]) (X : Site n → ℝ) :
    readout a b (ambient n c u z f *ᵥ X) =
      (readout a b X).store (c.eval (s ^ 2) * s) (u.eval (s ^ 2)) (z.eval (s ^ 2))
        (f.eval (s ^ 2) * s) := by
  have aux (x v y w : ℝ) := dotProduct_transpose_mulVec (ambient n c u z f)
    (mode a b x v y w) X
  simp only [symmetric, h.ambient_action, mode_dot] at aux
  have eq (x v y w : ℝ) := (aux x v y w).trans (dotProduct_comm _ _)
  simp only [symbol, mode_dot] at eq
  apply Amplitudes.ext
  · simpa [Amplitudes.store, mul_comm] using eq 1 0 0 0
  · simpa [Amplitudes.store, mul_comm, add_comm, add_left_comm] using eq 0 1 0 0
  · simpa [Amplitudes.store, mul_comm, add_comm, add_left_comm] using eq 0 0 1 0
  · simpa [Amplitudes.store, mul_comm, add_comm, add_left_comm, add_assoc] using eq 0 0 0 1

theorem Waves.readout_generator (h : Waves s a b) (X : Site n → ℝ) :
    readout a b (generator X) = (readout a b X).skew s := by
  have hc (y : ZMod n → ℝ) : a ⬝ᵥ (C n *ᵥ y) = s * (b ⬝ᵥ y) := by
    rw [← dotProduct_transpose_mulVec, C_transpose, neg_mulVec, h.1, neg_smul, neg_neg,
      dotProduct_smul, dotProduct_comm y, smul_eq_mul]
  have hd (y : ZMod n → ℝ) : b ⬝ᵥ (C n *ᵥ y) = -s * (a ⬝ᵥ y) := by
    rw [← dotProduct_transpose_mulVec, C_transpose, neg_mulVec, h.2, ← neg_smul,
      dotProduct_smul, dotProduct_comm y, smul_eq_mul]
  have hh (y : ZMod n → ℝ) : a ⬝ᵥ (H n *ᵥ y) = s ^ 2 * (a ⬝ᵥ y) := by
    rw [← dotProduct_transpose_mulVec, H_transpose, h.squared.1, dotProduct_smul,
      dotProduct_comm y, smul_eq_mul]
  have eq₀ : field (generator X) 0 = C n *ᵥ field X 1 - H n *ᵥ field X 2 := rfl
  have eq₁ : field (generator X) 1 = C n *ᵥ field X 0 := rfl
  have eq₂ : field (generator X) 2 = C n *ᵥ field X 3 + H n *ᵥ field X 0 := rfl
  have eq₃ : field (generator X) 3 = C n *ᵥ field X 2 := rfl
  simp only [readout, Amplitudes.skew, eq₀, eq₁, eq₂, eq₃, dotProduct_sub, dotProduct_add,
    hc, hd, hh, add_comm]

theorem readout_live (hn : 2 ∣ n) {X : Site n → ℝ} (live : Live X)
    (h : Waves 0 a b) : readout a b X = ⟨0, 0, 0, 0⟩ := by
  have ha : C n *ᵥ a = 0 := by simp [h.1]
  have hb : C n *ᵥ b = 0 := by simp [h.2]
  have hz := (live_iff hn X).mp live
  simp only [readout, hz _ _ ha, hz _ _ hb]

theorem ambient_live (hn : 2 ∣ n) (c u z f : ℝ[X]) {X : Site n → ℝ} (live : Live X) :
    Live (ambient n c u z f *ᵥ X) := by
  rw [live_iff hn]
  intro r y hy
  have h : Waves 0 y y := by simp [Waves, hy]
  have he := h.readout_ambient c u z f X
  rw [readout_live hn live h] at he
  simp [Amplitudes.store, readout] at he
  fin_cases r
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.mode_dot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.mode_dot

/-- info: 'Navier.Analysis.Hall.Stencil.Waves.readout_ambient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Waves.readout_ambient

/-- info: 'Navier.Analysis.Hall.Stencil.Waves.readout_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Waves.readout_generator

/-- info: 'Navier.Analysis.Hall.Stencil.readout_live' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.readout_live

/-- info: 'Navier.Analysis.Hall.Stencil.ambient_live' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.ambient_live
