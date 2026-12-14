import Mhd.Kyp.Hall.Locality.MagneticTransfer
import Mhd.Kyp.Hall.Locality.Response

/-!
# Translation averaging at zero contrast

Average the spatial conjugates of a weak storage. The resulting
convolution preserves both parity constraints in every channel.
The exchange term averages exactly, and the quadratic penalty can
only decrease. The physical radius and the rate are unchanged.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

namespace LiveAverage

open RadiusBound

variable {m R : ℕ} [NeZero (2*m)] {B : Storage m} {l : ℝ}

private def move (x : State m) (t : Fin (2*m)) : State m :=
  fun (a,i) => x (a,i+t)

private def translate (B : Storage m) (t : Fin (2*m)) : Storage m :=
  Matrix.of fun (a,i) (b,j) => B (a,i+t) (b,j+t)

def mean (B : Storage m) : Storage m :=
  (2*(m:ℝ))⁻¹ • ∑ t, translate B t

private theorem undo (x : State m) (t : Fin (2*m)) : move (move x (-t)) t = x := by
  funext ⟨a,i⟩
  simp [move]

private theorem move_live {x : State m} (hx : Live x) (t : Fin (2*m)) : Live (move x t) :=
  live_of_channels fun k => shift_balanced (balanced_channel hx k) t

private theorem move_dot (x y : State m) (t : Fin (2*m)) :
    move x t ⬝ᵥ move y t = x ⬝ᵥ y :=
  Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t)) _ _ (fun _ => rfl)

private theorem move_action (B : Storage m) (x : State m) (t : Fin (2*m)) :
    translate B t *ᵥ move x t = move (B *ᵥ x) t := by
  funext ⟨a,i⟩
  change (∑ j, translate B t (a,i) j * move x t j) = ∑ j, B (a,i+t) j * x j
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t)) _ _ (fun _ => rfl)

private theorem move_generator (x : State m) (t : Fin (2*m)) :
    G 0 (move x t) = move (G 0 x) t := by
  funext ⟨a,i⟩
  have step (f : Field m) : C (shift f t) i = C f (i+t) := by rw [← shift_C]; rfl
  have twice (f : Field m) : C (C (shift f t)) i = C (C f) (i+t) := by
    rw [← shift_C,step]
  have e (k : Fin 4) : (fun j => move x t (k,j)) = shift (fun j => x (k,j)) t := rfl
  rw [G_zero,G_zero]
  simp only [e,twice,step]
  rfl

private theorem performance_move (B : Storage m) (x : State m) (t : Fin (2*m)) :
    performance 0 l (translate B t) (move x t) = performance 0 l B x := by
  have hs : supply (move x t) = supply x :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  rw [performance,performance,hs,move_action,move_generator,move_dot]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem symmetric (hs : LiveSymm B) : LiveSymm (mean B) := by
  intro x y hx hy
  rw [mean,smul_mulVec,smul_mulVec,dotProduct_smul,smul_dotProduct,
    sum_mulVec,sum_mulVec,dotProduct_sum,sum_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← undo x t,← undo y t,move_action,move_action,move_dot,move_dot]
  exact hs _ _ (move_live hx _) (move_live hy _)

omit [NeZero (2*m)] in
private theorem dist (a b : Fin 4) (i j : Fin (2*m)) :
    distance (m := m) (a,i) (b,j) = min (i-j).val (2*m-(i-j).val) := by
  simp only [distance,Fin.val_sub]
  by_cases h : i.val < j.val
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem radius (hr : Radius R B) : Radius R (mean B) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ hij
  rw [mean,Matrix.smul_apply,Matrix.sum_apply]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun t _ => hr (a,i+t) (b,j+t) ?_
  rwa [dist,add_sub_add_right_eq_sub,← dist a b]

private theorem row (B : Storage m) (a b : Fin 4) (i j : Fin (2*m)) :
    mean B (a,i) (b,j+i) = mean B (a,0) (b,j) := by
  simp only [mean,Matrix.smul_apply,Matrix.sum_apply,translate,Matrix.of_apply,zero_add]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun t => ?_)
  simp only [Equiv.coe_addLeft,add_assoc]

theorem convolution (B : Storage m) (x : State m) (a : Fin 4) (i : Fin (2*m)) :
    (mean B *ᵥ x) (a,i) = ∑ j : Index m, mean B (a,0) j * shift (channel x j.1) j.2 i := by
  symm
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight i)) _ _ ?_
  rintro ⟨b,j⟩
  change mean B (a,0) (b,j) * x (b,i+j) = mean B (a,i) (b,j+i) * x (b,j+i)
  rw [row,add_comm i j]

private theorem preserves (B : Storage m) : Preserves (mean B) := by
  intro x hx
  apply live_of_channels
  intro a p
  have hz (j : Index m) := shift_balanced (balanced_channel hx j.1) j.2 p
  calc
    _ = ∑ j : Index m, mean B (a,0) j *
        ∑ i : Fin (2*m), if i.val%2 = p then shift (channel x j.1) j.2 i else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Index m)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val%2 = p <;> simp [channel,convolution,h]
    _ = 0 := by simp only [hz,mul_zero,Finset.sum_const_zero]

private theorem size_pos : 0 < 2*(m:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2*m))

private theorem total (B : Storage m) (x : State m) :
    (∑ t, translate B t *ᵥ x) = (2*(m:ℝ)) • (mean B *ᵥ x) := by
  rw [mean,smul_mulVec,sum_mulVec,smul_smul,mul_inv_cancel₀ size_pos.ne',one_smul]

omit [NeZero (2*m)] in
private theorem square (v : Fin (2*m) → ℝ) (a u : ℝ)
    (h : ∑ t, v t = 2*m*a) :
    2*m*(a-u)^2 ≤ ∑ t, (v t-u)^2 := by
  calc
    _ = ∑ t, (2*(a-u)*(v t-a)+(a-u)^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,h]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := Finset.sum_le_sum fun t _ => by linarith only [sq_nonneg (v t-a)]

private def charge (B : Storage m) (x : State m) (i : Fin (2*m)) :=
  ((B *ᵥ x) (2,i)-6/5*x (2,i))^2 + ((B *ᵥ x) (3,i)-6/5*x (3,i))^2

private theorem cost (B : Storage m) (x : State m) :
    2*m*(∑ i, charge (mean B) x i) ≤ ∑ t, ∑ i, charge (translate B t) x i := by
  rw [Finset.mul_sum,Finset.sum_comm (s := Finset.univ) (f := fun t i =>
    charge (translate B t) x i)]
  apply Finset.sum_le_sum
  intro i _
  have e (k : Fin 4) : ∑ t, (translate B t *ᵥ x) (k,i) = 2*m*((mean B *ᵥ x) (k,i)) := by
    rw [← Finset.sum_apply,total,Pi.smul_apply,smul_eq_mul]
  unfold charge
  rw [mul_add,Finset.sum_add_distrib]
  exact add_le_add (square _ _ _ (e 2)) (square _ _ _ (e 3))

theorem weak (hw : Weak 0 l B) : Weak 0 l (mean B) := by
  intro x hx
  have h : 0 ≤ ∑ t, performance 0 l (translate B t) x := by
    refine Finset.sum_nonneg fun t _ => ?_
    have e := performance_move (l := l) B (move x (-t)) t
    rw [undo] at e
    exact e.symm ▸ hw _ (move_live hx _)
  change 0 ≤ ∑ t, (supply x + 4*l*((translate B t *ᵥ x) ⬝ᵥ G 0 x) -
    15/4 * ∑ i, charge (translate B t) x i) at h
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← sum_dotProduct,total,smul_dotProduct,smul_eq_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  change 0 ≤ supply x + 4*l*((mean B *ᵥ x) ⬝ᵥ G 0 x) - 15/4 * ∑ i, charge (mean B) x i
  apply nonneg_of_mul_nonneg_right _ (size_pos (m := m))
  linarith only [h,cost B x]

end LiveAverage

open LiveAverage

/-- At zero contrast, imposing preservation of the live space costs
neither radius nor weak rate, even for site-dependent input storage. -/
theorem weak_average {m R : ℕ} [NeZero (2*m)] {l : ℝ} {B : Storage m}
    (hr : Radius R B) (hs : LiveSymm B) (hw : Weak 0 l B) :
    ∃ A : Storage m, Radius R A ∧ Preserves A ∧ LiveSymm A ∧ Weak 0 l A :=
  ⟨mean B,radius hr,preserves B,symmetric hs,weak hw⟩

end
end Mhd.Kyp.Hall.Model.Cycle
