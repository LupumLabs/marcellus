import Mhd.Kyp.Hall.Locality.ModeRigidity
import Mhd.Kyp.Hall.Locality.SeparatedPulses
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The first Fourier projection on one parity

A two-site translation rotates the sine and cosine by a nonzero angle.
This proves orthogonality and the required norm without a Fourier basis.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.RadiusBound
noncomputable section

open Mhd.HallCycle Matrix Real

variable {m : ℕ} [NeZero (2*m)]

def phase (L : ℕ) (i : Fin (2*m)) := ((i.val : ℝ)-L)*(π/m)

def cosine (L : ℕ) : Field m :=
  fun i => if i.val%2 = 1 then cos (phase L i) else 0

def sine (L : ℕ) : Field m :=
  fun i => if i.val%2 = 1 then sin (phase L i) else 0

omit [NeZero (2*m)] in
private theorem translate (L : ℕ) (i t : Fin (2*m)) (u : ℝ → ℝ)
    (hu : ∀ x, u (x+2*π) = u x) :
    u (phase L (i+t)) = u (phase L i + t.val*(π/m)) := by
  have hm : 0 < m := by have := i.isLt; omega
  unfold phase
  rw [Fin.val_add]
  by_cases h : i.val+t.val < 2*m
  · rw [Nat.mod_eq_of_lt h]
    congr 1
    push_cast
    ring
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
    ← hu (((((i.val+t.val-2*m : ℕ):ℝ))-L)*(π/m))]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

omit [NeZero (2*m)] in
private theorem parity (i t : Fin (2*m)) :
    (i+t).val%2 = (i.val+t.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]

omit [NeZero (2*m)] in
private theorem rotate (L : ℕ) (t : Fin (2*m)) (ht : t.val%2 = 0) :
    shift (cosine L) t = cos (t.val*(π/m)) • cosine L - sin (t.val*(π/m)) • sine L ∧
    shift (sine L) t = sin (t.val*(π/m)) • cosine L + cos (t.val*(π/m)) • sine L := by
  constructor <;> funext i
  all_goals
    have h : (i+t).val%2 = i.val%2 := by rw [parity]; omega
    by_cases hi : i.val%2 = 1
    · simp [shift,cosine,sine,h,hi,translate L i t cos cos_add_two_pi,
        translate L i t sin sin_add_two_pi,cos_add,sin_add]
      ring
    · simp [shift,cosine,sine,h,hi]

private theorem shift_dot (u v : Field m) (t : Fin (2*m)) :
    shift u t ⬝ᵥ shift v t = u ⬝ᵥ v :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

private theorem rotate_two (hm : 3 ≤ m) (L : ℕ) :
    let a := cos (2*(π/m))
    let b := sin (2*(π/m))
    let u := cosine (m := m) L
    let v := sine (m := m) L
    shift u 2 = a • u - b • v ∧ shift v 2 = b • u + a • v ∧
    shift u (-2) = a • u + b • v ∧ shift v (-2) = a • v - b • u := by
  let t := (2 : Fin (2*m))
  have ht : t.val = 2 := Nat.mod_eq_of_lt (show 2 < 2*m by omega)
  obtain ⟨a,b⟩ := rotate L t (by omega)
  rw [ht,Nat.cast_ofNat] at a b
  refine ⟨a,b,?_,?_⟩
  all_goals
    funext i
    have ha := congrFun a (i-t)
    have hb := congrFun b (i-t)
    simp only [shift,sub_add_cancel,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ha hb
    simp only [shift,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← sub_eq_add_neg,
      show (2 : Fin (2*m)) = t from rfl]
    have hc := sin_sq_add_cos_sq (2*(π/m))
    linarith only [congrArg (cos (2*(π/m)) * ·) ha,congrArg (sin (2*(π/m)) * ·) ha,
      congrArg (cos (2*(π/m)) * ·) hb,congrArg (sin (2*(π/m)) * ·) hb,
      congrArg (cosine L (i-t) * ·) hc,congrArg (sine L (i-t) * ·) hc]

private theorem ortho (hm : 3 ≤ m) (L : ℕ) :
    let u := cosine (m := m) L
    let v := sine (m := m) L
    u ⬝ᵥ v = 0 ∧ u ⬝ᵥ u = (m:ℝ)/2 ∧ v ⬝ᵥ v = (m:ℝ)/2 := by
  let u := cosine (m := m) L
  let v := sine (m := m) L
  have ht : 0 < sin (2*(π/m)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right (show (2:ℝ) < m by exact_mod_cast hm) pi_pos]
  have norm : u ⬝ᵥ u + v ⬝ᵥ v = (m:ℝ) := by
    rw [dotProduct,dotProduct,← Finset.sum_add_distrib]
    have a := lane_sum (m := m) 1 le_rfl (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at a
    refine Eq.trans ?_ a
    apply Finset.sum_congr rfl
    intro i _
    simp only [u,v,sine,cosine,lane]
    split
    · linarith only [sin_sq_add_cos_sq (phase L i)]
    simp
  obtain ⟨a,_,c,d⟩ := rotate_two hm L
  have move (x : Field m) : shift u 2 ⬝ᵥ x = u ⬝ᵥ shift x (-2) := by
    rw [← shift_dot u (shift x (-2)) 2]
    rw [show shift (shift x (-2)) 2 = x by ext i; simp [shift,add_assoc]]
  have s := move u
  have r := move v
  simp only [u,v,a,c,d,sub_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm (sine L) (cosine L)] at s r
  dsimp only
  unfold u v at norm
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ ht.ne' <;>
    linarith only [s,r,congrArg (sin (2*(π/m)) * ·) norm]

private theorem eigen (hm : 3 ≤ m) (L : ℕ) (a b : ℝ) :
    let g := a • cosine (m := m) L + b • sine L
    C (C g) = (-(sin (π/m))^2) • g := by
  have cc (f : Field m) : C (C f) =
      (1/4:ℝ) • (shift f 2 + shift f (-2) - (2:ℝ) • f) := by
    funext i
    have two : (1 : Fin (2*m)) + 1 = 2 := by
      apply Fin.ext
      rw [Fin.val_add,show (1:Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by omega)]
      rfl
    simp [shift,C,add_assoc,sub_eq_add_neg,two,← neg_add]
    ring
  obtain ⟨a₁,a₂,a₃,a₄⟩ := rotate_two hm L
  have lin (t : Fin (2*m)) :
      shift (a • cosine L + b • sine L) t =
        a • shift (cosine L) t + b • shift (sine L) t := rfl
  dsimp only
  rw [cc,lin,lin,a₁,a₂,a₃,a₄,cos_two_mul',cos_sq']
  funext i
  simp
  ring

/-- Projection to the two first harmonics on the odd sites. The residual
is orthogonal to every translate, including those on the even sites. -/
theorem odd_projection (hm : 3 ≤ m) (f : Field m) (L : ℕ)
    (hf : ∀ i, i.val%2 ≠ 1 → f i = 0) :
    ∃ g : Field m, C (C g) = (-(sin (π/m))^2) • g ∧
      (∀ t, (f-g) ⬝ᵥ shift g t = 0) ∧ 2*(f ⬝ᵥ cosine L)^2 ≤ m*(g ⬝ᵥ g) := by
  let u := cosine (m := m) L
  let v := sine (m := m) L
  let a := 2*(f ⬝ᵥ u)/m
  let b := 2*(f ⬝ᵥ v)/m
  let g := a • u + b • v
  obtain ⟨uv,uu,vv⟩ := ortho hm L
  have ru : (f-g) ⬝ᵥ u = 0 := by
    simp only [g,a,b,u,v,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
      dotProduct_comm (sine L) (cosine L),uv,uu,mul_zero,add_zero]
    field_simp
    ring
  have rv : (f-g) ⬝ᵥ v = 0 := by
    simp only [g,a,b,u,v,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
      uv,vv,mul_zero,zero_add]
    field_simp
    ring
  refine ⟨g,eigen hm L a b,?_,?_⟩
  · intro t
    by_cases ht : t.val%2 = 0
    · obtain ⟨r,s⟩ := rotate L t ht
      rw [show shift g t = a • shift u t + b • shift v t from rfl]
      simp only [u,v] at ru rv ⊢
      rw [r,s]
      simp [dotProduct_add,dotProduct_sub,dotProduct_smul,ru,rv]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val%2 = 1
    · have hz : (i+t).val%2 ≠ 1 := by rw [parity]; omega
      simp [shift,g,u,v,cosine,sine,hz]
    simp [g,u,v,cosine,sine,hi,hf i hi]
  have r : (f-g) ⬝ᵥ g = 0 := by rw [show g = a • u + b • v from rfl,dotProduct_add,
    dotProduct_smul,dotProduct_smul,ru,rv,smul_zero,smul_zero,add_zero]
  rw [sub_dotProduct] at r
  rw [← sub_eq_zero.mp r,show g = a • u + b • v from rfl,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  unfold a b u
  field_simp
  nlinarith only [sq_nonneg (f ⬝ᵥ v)]

end
end Mhd.Kyp.Hall.Model.Cycle.RadiusBound
