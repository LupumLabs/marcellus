import Mhd.Kyp.Hall.Locality.ModeRigidity
import Mhd.Kyp.Hall.Locality.SeparatedPulses
import Mhd.Kyp.Hall.Locality.SampledGrid
import Mhd.Kyp.Hall.Locality.SampledScalar

/-!
# Magnetic exchange on a real phase pair

The two phases live on the even sites. Their summed exchange is a cosine
polynomial even when the storage coefficients vary with position.
Only the cross block between magnetic channels enters this polynomial.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Matrix Real Mhd.Kyp.Hall.Locality.CosineExchange
open RadiusBound

variable {m R : ℕ} [NeZero (2*m)] {B : Storage m} {l h : ℝ}

private def exchange (B : Storage m) (f : Field m) :=
  (B *ᵥ put 0 f) ⬝ᵥ put 2 f

/-- The free parameter charges the magnetic cross block. Its zero value
recovers the affine test. -/
private theorem bounds (hs : LiveSymm B) (hw : Weak 0 l B) {f : Field m}
    (he : C (C f) = (-h) • f) (hh : 0 < h) (d : ℝ) :
    (2-(l*d)^2/15)*(f ⬝ᵥ f) ≤ l*(4*h-d)*exchange B f ∧
    2*l*h*exchange B f ≤ 7/5*(f ⬝ᵥ f) := by
  let a := put 0 f
  let b := put 1 (C f)
  let y := put 2 f
  let v := put 3 (C f)
  have hf := mode_balanced he hh
  have hg := balanced_centered_difference f
  have ha : Live a := live hf 0
  have hb : Live b := live hg 1
  have hy : Live y := live hf 2
  have hv : Live v := live hg 3
  have py : Penalized y := by intro i; norm_num [y,put,Fin.ext_iff]
  have en : C f ⬝ᵥ C f = h*(f ⬝ᵥ f) := by
    rw [C_skew,he,smul_dotProduct,smul_eq_mul]
    ring
  have yn : y ⬝ᵥ y = f ⬝ᵥ f := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [y,put,Fin.ext_iff,dotProduct]
  have ga : G 0 a = b - (-h) • y := by rw [show a = _ from rfl,(actions f).1,he,put_scale]
  have gb : G 0 b = (-h) • a := by rw [show b = _ from rfl,(actions (C f)).2.1,he,put_scale]
  have gy : G 0 y = v + (-h) • a := by rw [show y = _ from rfl,(actions f).2.2.1,he,put_scale]
  have gv : G 0 v = (-h) • y := by rw [show v = _ from rfl,(actions (C f)).2.2.2,he,put_scale]
  have ab : a ⬝ᵥ b = 0 := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [a,b,put,Fin.ext_iff]
  have ay : a ⬝ᵥ y = 0 := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [a,y,put,Fin.ext_iff]
  have symm {x z : State m} (hx : Live x) (hz : Live z) :
      (B *ᵥ x) ⬝ᵥ z = (B *ᵥ z) ⬝ᵥ x := (hs _ _ hx hz).symm.trans (dotProduct_comm _ _)
  have ta := hw.test_bound (u := (4:ℝ) • G 0 a - d • y) (d := d) ha py
    (sub_add_cancel _ _).symm
  have tb := hw.affine _ hb
  have ty := hw.affine _ hy
  have tv := hw.affine _ hv
  have sa : supply a = -(f ⬝ᵥ f) := by norm_num [a,supply_put]
  have sb : supply b = -(h*(f ⬝ᵥ f)) := by norm_num [b,supply_put,en]
  have sy : supply y = 7/5*(f ⬝ᵥ f) := by norm_num [y,supply_put]
  have sv : supply v = 7/5*(h*(f ⬝ᵥ f)) := by norm_num [v,supply_put,en]
  simp only [sa,sb,sy,sv,ga,gb,gy,gv,yn,dotProduct_add,dotProduct_sub,dotProduct_smul,
    sub_dotProduct,smul_mulVec,smul_dotProduct,smul_eq_mul,symm hb ha,symm hy ha,
    symm hv hy,ab,ay] at ta tb ty tv
  change (2-(l*d)^2/15)*(f ⬝ᵥ f) ≤ l*(4*h-d)*((B *ᵥ a) ⬝ᵥ y) ∧
    2*l*h*((B *ᵥ a) ⬝ᵥ y) ≤ 7/5*(f ⬝ᵥ f)
  constructor
  · apply le_of_mul_le_mul_left _ hh
    linarith only [mul_nonneg hh.le ta,tb]
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_nonneg hh.le ty,tv]

private def phase (k : Fin (m/2)) (u : ℝ → ℝ) : Field m :=
  fun i => if i.val%2 = 0 then u ((i.val:ℝ)*angle m k/2) else 0

private theorem eigen (hm : 3 ≤ m) (k : Fin (m/2)) (u : ℝ → ℝ)
    (hu : ∀ x n, u (x+(n:ℕ)*(2*π)) = u x)
    (hrot : ∀ x t, u (x+t) + u (x-t) = 2*cos t*u x) :
    C (C (phase k u)) = (-gap (m := m) k) • phase k u := by
  funext i
  have two : (2:Fin (2*m)).val = 2 := Nat.mod_eq_of_lt (show 2 < 2*m by omega)
  have step (j : Fin (2*m)) :
      (j+2).val = j.val+2 ∨ (j+2).val+2*m = j.val+2 := by
    rw [Fin.val_add,two]
    by_cases h : j.val+2 < 2*m
    · exact .inl (Nat.mod_eq_of_lt h)
    right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have hp := step i
  have hn := step (i-2)
  rw [sub_add_cancel] at hn
  have e : (m:ℝ)*angle m k = ↑(k.val+1)*(2*π) := by
    unfold angle
    push_cast
    field_simp
  have p : u ((i+2).val*angle m k/2) = u (i.val*angle m k/2+angle m k) := by
    rcases hp with h|h
    · rw [h]; push_cast; congr 1; ring
    rw [← hu _ (k.val+1),← e]
    congr 1
    have : ((i+2).val:ℝ)+2*m = i.val+2 := by exact_mod_cast h
    linear_combination angle m k/2*this
  have n : u ((i-2).val*angle m k/2) = u (i.val*angle m k/2-angle m k) := by
    rcases hn with h|h
    · rw [h]; push_cast; congr 1; ring
    conv_rhs => rw [← hu _ (k.val+1),← e]
    congr 1
    have : (i.val:ℝ)+2*m = (i-2).val+2 := by exact_mod_cast h
    linear_combination -angle m k/2*this
  have h := shift_eq (phase k u) i
  simp only [phase,show (i+2).val%2 = i.val%2 by omega,show (i-2).val%2 = i.val%2 by omega,
    p,n,Pi.smul_apply,smul_eq_mul,gap,node] at h ⊢
  split_ifs at h ⊢
  · rw [hrot] at h
    linarith only [h]
  linarith only [h]

/-- Every sample is attained by a nonzero real magnetic field. -/
theorem gap_eigen (hm : 3 ≤ m) (k : Fin (m/2)) :
    ∃ v : Field m, v ≠ 0 ∧ C (C v) = (-gap (m := m) k) • v := by
  refine ⟨phase k cos,?_,eigen hm k cos cos_add_nat_mul_two_pi ?_⟩
  · intro h
    simpa [phase] using congrFun h 0
  intro x t
  rw [cos_add,cos_sub]
  ring

private def hop (i j : Fin (2*m)) := distance (m := m) (2,i) (0,j) / 2

omit [NeZero (2*m)] in
private theorem cosine_hop (k : Fin (m/2)) (i j : Fin (2*m)) (hi : i.val%2 = 0)
    (hj : j.val%2 = 0) :
    cos (j.val*angle m k/2-i.val*angle m k/2) =
      cos ((hop i j:ℝ)*angle m k) := by
  have e : (m:ℝ)*angle m k = ↑(k.val+1)*(2*π) := by
    have hm : 0 < m := by omega
    unfold angle
    push_cast
    field_simp
  have cases : 2*hop i j + i.val = j.val ∨ 2*hop i j + j.val = i.val ∨
      2*hop i j + i.val = 2*m+j.val ∨ 2*hop i j + j.val = 2*m+i.val := by
    simp only [hop,distance]
    omega
  rcases cases with h|h|h|h
  · rw [← h]; push_cast; congr 1; ring
  · rw [← h,← cos_neg]; push_cast; congr 1; ring
  · have h' : 2*(hop i j:ℝ)+i.val = 2*m+j.val := by exact_mod_cast h
    conv_lhs => rw [← cos_add_nat_mul_two_pi _ (k.val+1),← e]
    congr 1
    linear_combination -angle m k/2*h'
  have h' : 2*(hop i j:ℝ)+j.val = 2*m+i.val := by exact_mod_cast h
  conv_lhs => rw [← cos_neg,← cos_add_nat_mul_two_pi _ (k.val+1),← e]
  congr 1
  linear_combination -angle m k/2*h'

open Polynomial Polynomial.Chebyshev

/-- Only even displacements within one parity class contribute. -/
def tracePoly (B : Storage m) : ℝ[X] :=
  ∑ i : Fin (2*m), ∑ j : Fin (2*m), if i.val%2 = 0 ∧ j.val%2 = 0 then
    Polynomial.C (B (2,i) (0,j)) * T ℝ (hop i j) else 0

omit [NeZero (2*m)] in
theorem trace_degree (hb : Radius R B) : (tracePoly B).natDegree ≤ R/2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  split
  · by_cases h : R < distance (m := m) (2,i) (0,j)
    · simp [hb _ _ h]
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_T,Int.natAbs_natCast]
    unfold hop
    omega
  simp

omit [NeZero (2*m)] in
private theorem eval_trace (B : Storage m) (k : Fin (m/2)) :
    (tracePoly B).eval (node m k) =
      exchange B (phase k cos) + exchange B (phase k sin) := by
  have act (f : Field m) : exchange B f = ∑ i, ∑ j, B (2,i) (0,j) * f j * f i := by
    simp only [exchange,mulVec,dotProduct,put,Fintype.sum_prod_type,mul_ite,mul_zero,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Finset.sum_mul]
  simp only [tracePoly,eval_finsetSum,act,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val%2 = 0
  · by_cases hj : j.val%2 = 0
    · simp only [hi,hj,true_and,if_true,eval_mul,eval_C,node,T_real_cos,phase,
        Int.cast_natCast,← cosine_hop k i j hi hj,cos_sub]
      ring
    simp [phase,hj]
  simp [phase,hi]

omit [NeZero (2*m)] in
private theorem energy (k : Fin (m/2)) :
    phase (m := m) k cos ⬝ᵥ phase k cos + phase k sin ⬝ᵥ phase k sin = (m:ℝ) := by
  rw [dotProduct,dotProduct,← Finset.sum_add_distrib]
  have a := lane_sum (m := m) 0 (by decide) (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at a
  refine Eq.trans ?_ a
  apply Finset.sum_congr rfl
  intro i _
  simp only [phase,lane]
  split
  · linarith only [sin_sq_add_cos_sq (i.val*angle m k/2)]
  simp

theorem sampled_bounds (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B)
    (k : Fin (m/2)) (d : ℝ) :
    (2-(l*d)^2/15)*m ≤ l*(4*gap (m := m) k-d)*(tracePoly B).eval (node m k) ∧
    2*l*gap (m := m) k*(tracePoly B).eval (node m k) ≤ 7/5*m := by
  have ec := eigen hm k cos cos_add_nat_mul_two_pi (by
    intro x t
    rw [cos_add,cos_sub]
    ring)
  have es := eigen hm k sin sin_add_nat_mul_two_pi (by
    intro x t
    rw [sin_add,sin_sub]
    ring)
  obtain ⟨a,b⟩ := bounds hs hw ec (gap_pos k) d
  obtain ⟨c,e⟩ := bounds hs hw es (gap_pos k) d
  rw [eval_trace,← energy (m := m) k]
  constructor <;> linarith only [a,b,c,e]


theorem sampled_rigidity (hm : 3 ≤ m) (hs : LiveSymm B) (hw : Weak 0 l B)
    (k : Fin (m/2)) :
    floorGain l (gap (m := m) k)*m ≤
      l*gap (m := m) k*(tracePoly B).eval (node m k) := by
  have ec := eigen hm k cos cos_add_nat_mul_two_pi (by
    intro x t
    rw [cos_add,cos_sub]
    ring)
  have es := eigen hm k sin sin_add_nat_mul_two_pi (by
    intro x t
    rw [sin_add,sin_sub]
    ring)
  rw [eval_trace,← energy (m := m) k,mul_add,mul_add]
  exact add_le_add (mode_rigidity hs hw ec (gap_pos k)) (mode_rigidity hs hw es (gap_pos k))

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
