import Mhd.Kyp.Hall.Locality.PhysicalAffineMode
import Mhd.Kyp.Hall.Locality.StencilStorage

/-!
# Realizing four polynomials on physical sites

Each power of the negative square of the centered difference costs two
sites. A final first difference supplies each mixed entry. The stencils
act on the original fields before either parity mean is removed.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Matrix Mhd.HallCycle Polynomial
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {m R : ℕ} [NeZero (2*m)]

private def power (m : ℕ) [NeZero (2*m)] : ℕ → Field m →ₗ[ℝ] Field m
  | 0 => LinearMap.id
  | n+1 => -((centeredMap m).comp ((centeredMap m).comp (power m n)))

private theorem step (n : ℕ) (x : Field m) :
    power m (n+1) x = -Cycle.C (Cycle.C (power m n x)) := by rw [power]; rfl

private def stencil (p : ℝ[X]) : Field m →ₗ[ℝ] Field m :=
  ∑ n ∈ Finset.range (p.natDegree+1), p.coeff n • power m n

private theorem pairing {s : ℝ} {f : Field m} (he : Cycle.C (Cycle.C f) = (-(s^2)) • f)
    (p : ℝ[X]) (x : Field m) : f ⬝ᵥ stencil p x = p.eval (s^2) * (f ⬝ᵥ x) := by
  have pow (n : ℕ) : f ⬝ᵥ power m n x = (s^2)^n * (f ⬝ᵥ x) := by
    induction n with
    | zero => simp [power]
    | succ n h =>
      rw [step,dotProduct_neg,C_skew,C_skew,he,smul_dotProduct,h,pow_succ,smul_eq_mul]
      ring
  simp only [stencil,LinearMap.sum_apply,LinearMap.smul_apply,dotProduct_sum,dotProduct_smul,
    pow,smul_eq_mul,eval_eq_sum_range,Finset.sum_mul,mul_assoc]

private theorem support {x : Field m} {j : Index m}
    (h : ∀ i : Index m, 0 < distance i j → x i.2 = 0) (p : ℝ[X]) :
    ∀ i : Index m, 2*p.natDegree < distance i j → stencil p x i.2 = 0 := by
  have pow (n : ℕ) : ∀ i : Index m, 2*n < distance i j → power m n x i.2 = 0 := by
    induction n with
    | zero => simpa [power] using h
    | succ n ih =>
      intro i hi
      rw [step,Pi.neg_apply,Stencil.propagate (Stencil.propagate ih) i (by omega),neg_zero]
  intro i hi
  simp only [stencil,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_range] at hn
  rw [pow n i (by omega),smul_zero]

private theorem diff_support {x : Field m} {j : Index m}
    (h : ∀ i : Index m, 0 < distance i j → x i.2 = 0) {p : ℝ[X]}
    (hp : p = 0 ∨ 2*p.natDegree+1 ≤ R) (i : Index m) (hi : R < distance i j) :
    Cycle.C (stencil p x) i.2 = 0 := by
  rcases hp with rfl|hp
  · simp [stencil,Cycle.C]
  exact Stencil.propagate (support h p) i (by omega)

private def operator (D : Design R) (r : ℝ) : State m →ₗ[ℝ] State m where
  toFun x :=
    let y (p : ℝ[X]) (k) := stencil p (channel x k)
    fun (a,i) => 6/5*x (a,i) + r * ![
      Cycle.C (y D.u 1) i + y D.p 2 i,
      y D.w 3 i - Cycle.C (y D.u 0) i,
      y D.p 0 i + Cycle.C (y D.v 3) i,
      y D.w 1 i - Cycle.C (y D.v 2) i] a
  map_add' x y := by
    have e (a) : channel (x+y) a = channel x a + channel y a := rfl
    have c (u v : Field m) : Cycle.C (u+v) = Cycle.C u + Cycle.C v := map_add (centeredMap m) _ _
    funext ⟨a,i⟩
    fin_cases a <;> simp [e,c] <;> ring
  map_smul' c x := by
    have e (a) : channel (c • x) a = c • channel x a := rfl
    funext ⟨a,i⟩
    fin_cases a <;> simp [e,C_scale] <;> ring

def Design.matrix (D : Design R) (r : ℝ) : Storage m := LinearMap.toMatrix' (operator D r)

private theorem apply_matrix (D : Design R) (r : ℝ) (x : State m) :
    D.matrix r *ᵥ x = operator D r x := by
  rw [Design.matrix,← toLin'_apply,toLin'_toMatrix']

theorem Design.radius (D : Design R) (r : ℝ) : Radius R (m := m) (D.matrix r) := by
  intro i j hi
  let x : State m := Pi.single j 1
  have h (a : Fin 4) (z : Index m) (hz : 0 < distance z j) : channel x a z.2 = 0 := by
    have hn : (a,z.2) ≠ j := by intro e; rw [← e] at hz; simp [distance] at hz
    simp [x,channel,hn]
  have hx : x i = 0 := h i.1 i (by omega)
  have he : D.matrix r i j = (D.matrix r *ᵥ x) i := by
    rw [show x = Pi.single j 1 from rfl,mulVec_single_one]
    rfl
  have hu (k) := diff_support (h k) D.hu i hi
  have hv (k) := diff_support (h k) D.hv i hi
  have hp (k) := support (h k) D.p i (D.hp.trans_lt hi)
  have hw (k) := support (h k) D.w i (D.hw.trans_lt hi)
  rw [he,apply_matrix]
  obtain ⟨a,i⟩ := i
  fin_cases a <;> simp only [operator,LinearMap.coe_mk,AddHom.coe_mk,hx,hu,hv,hp,hw] <;> norm_num

def Design.block (D : Design R) (r s : ℝ) := Recovery.block (r*(s*D.u.eval (s^2)))
  (r*D.p.eval (s^2)) (r*D.w.eval (s^2)) (r*(s*D.v.eval (s^2)))

theorem Design.action (D : Design R) (r : ℝ) (w : Waves m) (x : State m) (i) :
    w.mode (D.matrix r *ᵥ x) i = D.block r (w.s i) *ᵥ w.mode x i := by
  let y (p : ℝ[X]) (a) := stencil p (channel x a)
  have rows :
      channel (operator D r x) 0 = (6/5:ℝ) • channel x 0 + r • (Cycle.C (y D.u 1) + y D.p 2) ∧
      channel (operator D r x) 1 = (6/5:ℝ) • channel x 1 + r • (y D.w 3 - Cycle.C (y D.u 0)) ∧
      channel (operator D r x) 2 = (6/5:ℝ) • channel x 2 + r • (y D.p 0 + Cycle.C (y D.v 3)) ∧
      channel (operator D r x) 3 = (6/5:ℝ) • channel x 3 + r • (y D.w 1 - Cycle.C (y D.v 2)) :=
    ⟨rfl,rfl,rfl,rfl⟩
  have ge : Cycle.C (Cycle.C (w.g i)) = (-(w.s i)^2) • w.g i := by
    rw [w.backward,C_scale,w.forward,smul_smul,mul_neg,sq]
  obtain ⟨a,b,c,d⟩ := rows
  rw [apply_matrix]
  funext k
  rw [mulVec,dotProduct,Fin.sum_univ_four]
  fin_cases k <;> simp [Waves.mode,Waves.basis,mulVec,Design.block,Recovery.block,
    Fin.ext_iff,a,b,c,d,y,dotProduct_add,dotProduct_sub,dotProduct_smul,
    w.magnetic_C,w.velocity_C,pairing (w.eigen i),pairing ge] <;> ring

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
