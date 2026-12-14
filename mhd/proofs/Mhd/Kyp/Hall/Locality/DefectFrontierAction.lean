import Mhd.Kyp.Hall.Locality.AutomaticWindow

/-!
# Local commutators with the inhomogeneous Hall generator

Commutation with the generator preserves bilinear symmetry on live inputs
and costs at most two physical sites. The optional preservation condition
lets the same construction work with or without invariant storage.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle

variable {m R S : ℕ} {p : Prop} {A B : Storage m}

structure Local (p : Prop) (R : ℕ) (A : Storage m) : Prop where
  radius : Radius R A
  symm : LiveSymm A
  invariant : p → Preserves A

theorem Local.mono (h : Local p R A) (hr : R ≤ S) : Local p S A :=
  ⟨fun i j hij => h.radius i j (hr.trans_lt hij),h.symm,h.invariant⟩

theorem Local.add (a : Local p R A) (b : Local p R B) : Local p R (A+B) := by
  refine ⟨fun i j h => by simp [a.radius i j h,b.radius i j h],?_,?_⟩
  · intro x y hx hy
    rw [add_mulVec,add_mulVec,dotProduct_add,add_dotProduct,a.symm x y hx hy,b.symm x y hx hy]
  intro hp x hx
  rw [add_mulVec]
  exact (liveSpace m).add_mem (a.invariant hp x hx) (b.invariant hp x hx)

theorem Local.scale (a : Local p R A) (t : ℝ) : Local p R (t • A) := by
  refine ⟨fun i j h => by simp [a.radius i j h],?_,?_⟩
  · intro x y hx hy
    rw [smul_mulVec,smul_mulVec,dotProduct_smul,smul_dotProduct,a.symm x y hx hy]
  intro hp x hx
  rw [smul_mulVec]
  exact (liveSpace m).smul_mem _ (a.invariant hp x hx)

theorem local_one : Local p R (1 : Storage m) := by
  refine ⟨fun i j h => Matrix.one_apply_ne ?_,fun x y _ _ => by simp,fun _ x hx => by simpa⟩
  rintro rfl
  simp [distance] at h

def weight (w : Fin 4 → ℝ) : Storage m := diagonal (fun i => w i.1)

theorem weight_apply (w : Fin 4 → ℝ) (x : State m) (k : Fin 4) :
    channel (weight w *ᵥ x) k = w k • channel x k := by
  ext i
  simp [weight,channel,mulVec_diagonal]

theorem local_weight (w : Fin 4 → ℝ) : Local p R (weight (m := m) w) := by
  constructor
  · intro i j h
    exact diagonal_apply_ne _ (by rintro rfl; simp [distance] at h)
  · intro x y _ _
    rw [dot_channels,dot_channels (weight w *ᵥ x)]
    simp only [weight_apply,dotProduct_smul,smul_dotProduct]
  intro _ x hx
  apply live_of_channels
  intro k
  rw [weight_apply]
  intro a
  simpa [Finset.mul_sum,mul_ite] using congrArg (w k * ·) (balanced_channel hx k a)

private theorem triangle (i j k : Index m) :
    distance i k ≤ distance i j + distance j k := by
  simp only [distance]
  omega

private theorem product (ha : Radius R A) (hb : Radius S B) : Radius (R+S) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h' : R < distance i k
  · exact mul_eq_zero_of_left (ha i k h') _
  exact mul_eq_zero_of_right _ (hb k j (by have := triangle i k j; omega))

variable [NeZero (2*m)] {c : ℝ}

private def actionMap (c : ℝ) : State m →ₗ[ℝ] State m where
  toFun := G c
  map_add' x y := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G,Matrix.cons_val,H,C] <;> ring
  map_smul' a x := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G,Matrix.cons_val,H,C] <;> ring

def action (c : ℝ) : Storage m := LinearMap.toMatrix' (actionMap c)

theorem act (c : ℝ) (x : State m) : action c *ᵥ x = G c x := by
  rw [action,← Matrix.toLin'_apply]
  simp [actionMap]

theorem skew (c : ℝ) (x y : State m) : G c x ⬝ᵥ y = -(x ⬝ᵥ G c y) := by
  have h := generator_orthogonal c (x+y)
  rw [← act,mulVec_add,act,act,add_dotProduct,dotProduct_add,dotProduct_add,
    generator_orthogonal,generator_orthogonal,dotProduct_comm y] at h
  linarith

private theorem neighbor (i : Fin (2*m)) (k : Fin 4) :
    distance (m := m) (k,i) (k,i+1) ≤ 1 := by
  have hm : 2*m ≠ 0 := NeZero.ne _
  have h : (1 : Fin (2*m)).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*m by omega)
  simp only [distance,Fin.val_add,h]
  by_cases hi : i.val+1 < 2*m
  · rw [Nat.mod_eq_of_lt hi]
    omega
  rw [show i.val + 1 = 2*m by omega,Nat.mod_self]
  omega

private theorem reach (k : Fin 4) (i : Fin (2*m)) (j : Index m) (a : ℕ)
    (h : a+1 < distance (m := m) (k,i) j) :
    a < distance (m := m) (k,i+1) j ∧ a < distance (m := m) (k,i-1) j := by
  have h₁ := neighbor i k
  have h₂ := neighbor (i-1) k
  rw [sub_add_cancel,show distance (m := m) (k,i-1) (k,i) =
    distance (m := m) (k,i) (k,i-1) by simp only [distance,add_comm]] at h₂
  have := triangle (k,i) (k,i+1) j
  have := triangle (k,i) (k,i-1) j
  omega

theorem action_radius (c : ℝ) : Radius 2 (action (m := m) c) := by
  rintro ⟨k,i⟩ j h
  have van (a : Fin 4) (u : Fin (2*m)) (hu : 0 < distance (m := m) (k,u) j) :
      (Pi.single j (1:ℝ) : State m) (a,u) = 0 := by
    apply Pi.single_eq_of_ne
    rintro rfl
    simp [distance] at hu
  have hd (a : Fin 4) (u : Fin (2*m)) (hu : 1 < distance (m := m) (k,u) j) :
      C (fun t => (Pi.single j (1:ℝ) : State m) (a,t)) u = 0 := by
    obtain ⟨e,f⟩ := reach k u j 0 hu
    rw [C,van _ _ e,van _ _ f]
    norm_num
  have hh (a : Fin 4) : H c (fun t => (Pi.single j (1:ℝ) : State m) (a,t)) i = 0 := by
    obtain ⟨e,f⟩ := reach k i j 1 h
    simp only [H,Pi.neg_apply,C.eq_def (i := i),hd _ _ e,hd _ _ f]
    norm_num
  have d := hd (u := i) (hu := by omega)
  change (action c).col j (k,i) = 0
  rw [← mulVec_single_one,act]
  fin_cases k <;> simp only [G,d,hh] <;> norm_num

def comm (c : ℝ) (A : Storage m) := A * action c - action c * A

theorem comm_pair (c : ℝ) (A : Storage m) (x y : State m) :
    (comm c A *ᵥ x) ⬝ᵥ y = (A *ᵥ G c x) ⬝ᵥ y + (A *ᵥ x) ⬝ᵥ G c y := by
  rw [comm,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,act,act,sub_dotProduct,skew,sub_neg_eq_add]

theorem Local.comm (a : Local p R A) (c : ℝ) : Local p (R+2) (comm c A) := by
  constructor
  · intro i j h
    rw [DefectFrontier.comm,Matrix.sub_apply,product a.radius (action_radius c) i j h,
      product (action_radius c) a.radius i j (by omega),sub_zero]
  · intro x y hx hy
    rw [dotProduct_comm x,comm_pair,comm_pair,
      ← a.symm _ _ (Window.generator_live c y) hx,← a.symm _ _ hy (Window.generator_live c x),
      dotProduct_comm (G c y),dotProduct_comm y,add_comm]
  intro hp x hx
  rw [DefectFrontier.comm,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,act,act]
  exact (liveSpace m).sub_mem (a.invariant hp _ (Window.generator_live c x))
    (Window.generator_live c _)



/-- Symmetric multiplication by an on-site weight does not enlarge the stencil. -/
def jordan (A B : Storage m) := A * B + B * A

omit [NeZero (2*m)] in
theorem Local.jordan (a : Local p R A) (b : Local True 0 B) (full : ∀ x y, x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y) :
    Local p R (jordan A B) := by
  constructor
  · intro i j h
    rw [DefectFrontier.jordan,Matrix.add_apply,product a.radius b.radius i j h,
      product b.radius a.radius i j (by omega),add_zero]
  · intro x y hx hy
    simp only [DefectFrontier.jordan,add_mulVec,← mulVec_mulVec,dotProduct_add,add_dotProduct]
    rw [a.symm _ _ hx (b.invariant trivial y hy),full x,full (A *ᵥ x),
      a.symm _ _ (b.invariant trivial x hx) hy,add_comm]
  intro hp x hx
  rw [DefectFrontier.jordan,add_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  exact (liveSpace m).add_mem (a.invariant hp _ (b.invariant trivial x hx))
    (b.invariant trivial _ (a.invariant hp x hx))



/-- The last velocity projection only sees the first difference in G. -/
theorem last_radius (c : ℝ) : Radius 1 (comm c (weight (m := m) ![0,0,0,1])) := by
  rintro ⟨k,i⟩ j h
  have van (a : Fin 4) (u : Fin (2*m)) (hu : 0 < distance (m := m) (k,u) j) :
      (Pi.single j (1:ℝ) : State m) (a,u) = 0 := by
    apply Pi.single_eq_of_ne
    rintro rfl
    simp [distance] at hu
  obtain ⟨e,f⟩ := reach k i j 0 h
  change (comm c (weight ![0,0,0,1])).col j (k,i) = 0
  rw [← mulVec_single_one,comm,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,act,act]
  fin_cases k <;> simp [G,H,C,weight,mulVec_diagonal,Matrix.cons_val,van _ _ e,van _ _ f]

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
