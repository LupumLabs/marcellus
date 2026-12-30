import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialCrowd

/-! # Polynomial Maxwell from the part of the integral in crowded components

One common large component contains the entire set of arrivals at each
remaining point. The component may vary with the terminal position. No
measurable selection of representatives is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialResidual

open Electrostatics Level Challenge JointTailSlice JointWeakFloor
open JointTailPrice JointTailGrid JointTailDebit JointTailSparse JointTailRoster
open JointTailCrowd JointPolynomialPrice
open JointTailComponent JointTailTrace JointTailNamed
open JointPolynomialCrowd RayTwistDense
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

omit [NeZero n] in
theorem absorb {D c : ℕ} {R : ℝ≥0∞} (hd : 128 ≤ D)
    (bal : (D:ℝ≥0∞) * m ≤ 32*m + D*c + 2*D*R) (cap : 4*R ≤ (m:ℝ≥0∞)) :
    m ≤ 4*c := by
  have up : (2:ℝ≥0∞)*(D*m) ≤ 64*m + 2*D*c + D*m := calc
    _ ≤ _ := mul_le_mul_right bal 2
    _ = 64*(m:ℝ≥0∞) + 2*D*c + D*(4*R) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right cap _)
  have nat : 2*(D*m) ≤ 64*m + 2*D*c + D*m := by exact_mod_cast up
  apply le_of_mul_le_mul_left _ (show 0 < D by omega)
  nlinarith [Nat.mul_le_mul_right m hd]

theorem charge (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z)
    (cap : 4 * rest s τ ≤ (m : ℝ≥0∞)) :
    m ≤ 4 * JointTailCrowd.cost n (linear n) (bits n) (light s (level n) (rooms n)).card := by
  have hd := room hn
  have inequality := balance (by omega) hp hq h s (show 3 ≤ bits n by omega)
    (level n) (rooms n) (linear n)
  apply absorb hd.2.1 _ cap
  simpa only [rest,remaining,mass,linear,bits,Nat.cast_pow,Nat.cast_ofNat] using inequality

/-- Open. The cap concerns the actual residual positions at linear depth. -/
def Window : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∃ (w : Path.P n) (z : Fin (maxCount n) → Space), Ready w ∧ (∑ i, w.2 i) ≠ 0 ∧
      ∃ (s : Sample w.1 w.2 0 z) (τ : ℝ), Floor w.1 w.2 τ ∧
        4 * rest s τ ≤ maxCount n

theorem implied (h : JointPolynomialGate.Linear) : Window := by
  filter_upwards [h] with n ok inst
  obtain ⟨w,z,ready,net,s,τ,floor,cap⟩ := ok
  have sub : remaining s τ ⊆ core s τ (linear n) := fun _ hy => JointTailCrowd.subset s hy.1
  exact ⟨w,z,ready,net,s,τ,floor,(mul_le_mul_right (RayApart.mono _ _ sub) 4).trans cap⟩

theorem isolated (h : Window) : ∃ C : ℕ, IsolatedBound (fun n => C * n^55) := by
  obtain ⟨B,price⟩ := JointPolynomialCrowd.bounds
  apply JointPolynomialGate.extend (c := 4*B)
  filter_upwards [h,eventually_ge_atTop 128] with n ok hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨w,z,ready,_,s,τ,floor,cap⟩ := ok
  have le := charge hn ready.data.inj ready.data.active floor s cap
  rw [mul_assoc]
  exact le.trans (Nat.mul_le_mul_left 4 (price hn ⟨0,ready.data.active 0⟩ s))

theorem polynomial (h : Window) : PolynomialMaxwell := by
  obtain ⟨C,bd⟩ := isolated h
  exact ⟨C,55,bd⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialResidual
