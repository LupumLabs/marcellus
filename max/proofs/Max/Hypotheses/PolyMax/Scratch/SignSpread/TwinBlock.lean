import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayOrdinary

/-! # Adding axial field and differential data

At a point on the axis we keep the force and half the transverse
eigenvalue difference. Trace zero determines the two transverse
entries from that difference and the axial derivative. The latter
will be recovered from the physical time graph.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBlock

open Electrostatics ReplaySites Finset

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
attribute [local simp] Matrix.cons_val_two

abbrev Block := Space × (Space → Space)

def single (x p : Space) (q : ℝ) : Block :=
  ((q/dist x p^3) • (x-p),fun v =>
    (q/dist x p^3) • v - (3*q/dist x p^5 * ⟪x-p,v⟫) • (x-p))

theorem sources {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    (∑ i, single x (p i) (q i)) = (field p q x,fun v => jacobian p q x v) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  rw [Prod.snd_sum]
  funext v
  rw [Finset.sum_apply]
  exact (jacobian_apply ..).symm

def diag (a b : ℝ) (v : Space) : Space :=
  !₂[a*v 0,(-a/2-b)*v 1,(-a/2+b)*v 2]

structure Form (B : Block) (f b : ℝ) : Prop where
  value : B.1 = point f
  slope : ∃ a, ∀ v, B.2 v = diag a b v

variable {f g a b : ℝ} {A B : Block}

theorem Form.add (h : Form A f a) (l : Form B g b) : Form (A+B) (f+g) (a+b) := by
  obtain ⟨c,s⟩ := h.slope
  obtain ⟨d,t⟩ := l.slope
  constructor
  · change A.1 + B.1 = point _
    rw [h.value,l.value,vector,vector,vector,add_smul]
  refine ⟨c+d,fun v => ?_⟩
  change A.2 v + B.2 v = _
  rw [s,t]
  ext i
  fin_cases i <;> simp [diag] <;> ring

theorem Form.sum {ι : Type} {v : ι → Block} {u z : ι → ℝ} {S : Finset ι}
    (h : ∀ i ∈ S, Form (v i) (u i) (z i)) :
    Form (∑ i ∈ S, v i) (∑ i ∈ S, u i) (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨ReplaySites.zero.symm,0,fun w => ?_⟩
    change (0 : Space) = _
    ext i
    fin_cases i <;> simp [diag]
  | @insert i S out ih =>
    simp only [sum_insert out]
    exact (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem distance (s c : ℝ) : dist (point s) (point c) = |s-c| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  norm_num [point,Real.dist_eq,sq_abs]

theorem axial {s c : ℝ} (q : ℝ) (ne : s-c ≠ 0) :
    Form (single (point s) (point c) q) (q*((s-c)/|s-c|^3)) 0 := by
  have h := abs_pos.mpr ne
  constructor
  · simp only [single,distance]
    ext i
    fin_cases i <;> simp [point]
    ring
  refine ⟨-2*q/|s-c|^3,fun v => ?_⟩
  simp only [single,distance]
  ext i
  fin_cases i <;> norm_num [diag,point,PiLp.inner_apply,Fin.sum_univ_three] <;>
    field_simp <;> first | exact Or.inl trivial | (rw [sq_abs]; ring!) | ring!

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBlock
