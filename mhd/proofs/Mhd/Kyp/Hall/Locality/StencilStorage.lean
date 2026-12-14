import Mhd.Kyp.Hall.Locality.StencilMode
import Mhd.Kyp.Hall.Locality.StencilPolynomial
import Mhd.Kyp.Hall.Locality.WaveStorage

/-!
# A physical realization of the divided-difference stencil

Both the differentiated and the undifferentiated channels use the same
kernel. A final second difference constructs the velocity coupling.
The support bound applies before removing either parity mean.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Stencil
noncomputable section

open Matrix Mhd.HallCycle
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {m : ℕ} [NeZero (2*m)]

private def operator (Z : Field m →ₗ[ℝ] Field m) : State m →ₗ[ℝ] State m where
  toFun x :=
    let y (k) := Z (channel x k)
    fun (k,i) => 6/5*x (k,i) + ![
      C (y 1) i / 2 + y 2 i,
      y 3 i + C (C (y 3)) i / 2 - C (y 0) i / 2,
      y 0 i - C (y 3) i / 2,
      y 1 i + C (C (y 1)) i / 2 + C (y 2) i / 2] k
  map_add' u v := by
    have e (k : Fin 4) : channel (u+v) k = channel u k + channel v k := rfl
    funext ⟨k,i⟩
    fin_cases k <;> simp [e,C] <;> ring
  map_smul' a u := by
    have e (k : Fin 4) : channel (a • u) k = a • channel u k := rfl
    funext ⟨k,i⟩
    fin_cases k <;> simp [e,C_scale] <;> ring

/-- Degree parameter `d` uses radius `2*d` on the original cycle. -/
def matrix (m : ℕ) [NeZero (2*m)] (a b : ℝ) (d : ℕ) : Storage m :=
  LinearMap.toMatrix' (operator (b • kernel m a d))

private theorem apply_matrix (a b : ℝ) (d : ℕ) (x : State m) :
    matrix m a b d *ᵥ x = operator (b • kernel m a d) x := by
  rw [matrix,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']

theorem radius (a b : ℝ) (d : ℕ) : Radius (2*d) (matrix m a b d) := by
  intro i j hi
  let x : State m := Pi.single j 1
  have h (k : Fin 4) (u : Index m) (hu : 0 < distance u j) : channel x k u.2 = 0 := by
    have hn : (k,u.2) ≠ j := by
      intro e
      rw [← e] at hu
      simp [distance] at hu
    simp [channel,x,hn]
  have hx : x i = 0 := h i.1 i (by omega)
  have e : matrix m a b d i j = (matrix m a b d *ᵥ x) i := by
    rw [show x = Pi.single j 1 from rfl,mulVec_single_one]
    rfl
  rw [e,apply_matrix]
  cases d with
  | zero =>
    obtain ⟨k,i⟩ := i
    fin_cases k <;> simp [operator,kernel,C] <;> exact hx
  | succ n =>
    have hz (k : Fin 4) (u : Index m) (hu : 2*n < distance u j) :
        (b • kernel m a (n+1)) (channel x k) u.2 = 0 := by
      simp [support (h k) a n u hu]
    have hc (k : Fin 4) := propagate (hz k)
    have hcc (k : Fin 4) := propagate (hc k)
    have hy (k) := hz k i (by omega)
    have hg (k) := hc k i (by omega)
    have hh (k) := hcc k i (by omega)
    obtain ⟨k,i⟩ := i
    fin_cases k <;> simp only [operator,LinearMap.coe_mk,AddHom.coe_mk,
      hx,hy,hg,hh] <;> norm_num

private theorem rows (Z : Field m →ₗ[ℝ] Field m) (x : State m) :
    let v := channel x
    let y (k) := Z (v k)
    channel (operator Z x) 0 = (6/5:ℝ) • v 0 + ((1/2:ℝ) • C (y 1) + y 2) ∧
    channel (operator Z x) 1 = (6/5:ℝ) • v 1 +
      (y 3 + (1/2:ℝ) • C (C (y 3)) - (1/2:ℝ) • C (y 0)) ∧
    channel (operator Z x) 2 = (6/5:ℝ) • v 2 + (y 0 - (1/2:ℝ) • C (y 3)) ∧
    channel (operator Z x) 3 = (6/5:ℝ) • v 3 +
      (y 1 + (1/2:ℝ) • C (C (y 1)) + (1/2:ℝ) • C (y 2)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> simp [channel,operator] <;> ring

theorem action (w : Waves m) (a b : ℝ) (d : ℕ) (x : State m) (i) :
    w.mode (matrix m a b d *ᵥ x) i =
      block (w.s i) (b*symbol a (w.s i) d) *ᵥ w.mode x i := by
  let Z := b • kernel m a d
  have f (v : Field m) : w.f i ⬝ᵥ Z v = b*(symbol a (w.s i) d * (w.f i ⬝ᵥ v)) := by
    rw [show Z v = b • kernel m a d v from rfl,dotProduct_smul,pairing (w.eigen i)]
    rfl
  have g (v : Field m) : w.g i ⬝ᵥ Z v = b*(symbol a (w.s i) d * (w.g i ⬝ᵥ v)) := by
    have e : C (C (w.g i)) = (-(w.s i)^2) • w.g i := by
      rw [w.backward,C_scale,w.forward,smul_smul,mul_neg,sq]
    rw [show Z v = b • kernel m a d v from rfl,dotProduct_smul,pairing e]
    rfl
  obtain ⟨r,t,u,v⟩ := rows Z x
  rw [apply_matrix]
  funext k
  change w.mode (operator Z x) i k = _
  rw [mulVec,dotProduct,Fin.sum_univ_four]
  fin_cases k <;> simp [Waves.mode,Waves.basis,mulVec,block,Fin.ext_iff,r,t,u,v,
    dotProduct_add,dotProduct_sub,dotProduct_smul,w.magnetic_C,w.velocity_C,f,g] <;> ring

end
end Mhd.Kyp.Hall.Model.Cycle.Stencil
