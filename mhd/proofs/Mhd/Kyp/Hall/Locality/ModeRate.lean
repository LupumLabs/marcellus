import Mhd.Kyp.Hall.Locality.DarkWave
import Mhd.Kyp.Hall.Locality.Green

/-!
# A rate obstruction independent of contrast and storage size

Mix the first magnetic channel with the last velocity channel before
testing one spatial mode. The penalty absorbs the errors in the last
two channels. Live symmetry cancels the remaining storage pairings.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Mhd.HallCycle Matrix Real

variable {m : ℕ} [NeZero (2*m)] {B : Storage m} {c l h : ℝ}

private def place (k : Fin 4) (f : Field m) : State m :=
  fun (j,i) => if k = j then f i else 0

private theorem live_C (k : Fin 4) (f : Field m) : Live (place k (C f)) := by
  intro b
  obtain ⟨j,p⟩ := b
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [place, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hk : k = j
  · subst j
    simpa [mask,block,ite_mul] using balanced_centered_difference f p
  simp [mask,block,hk]

private theorem live_mode {f : Field m} (he : C (C f) = (-h) • f) (hh : 0 < h)
    (k : Fin 4) : Live (place k f) := by
  intro b
  have hv := live_C k (C f) b
  have scale : place k (C (C f)) = (-h) • place k f := by
    rw [he]
    funext ⟨j,i⟩
    simp [place,mul_ite]
  rw [scale,dotProduct_smul,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr hh.ne')

omit [NeZero (2*m)] in
private theorem supply_place (k : Fin 4) (f : Field m) :
    supply (place k f) = (if k.val < 2 then -1 else 7/5) * (f ⬝ᵥ f) := by
  unfold supply dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases k <;> norm_num [place, Fin.ext_iff, sq]

omit [NeZero (2*m)] in
private theorem offset_symm (hs : LiveSymm B) {x y : State m} (hx : Live x) (hy : Live y) :
    (B *ᵥ x - (6/5 : ℝ) • x) ⬝ᵥ y = (B *ᵥ y - (6/5 : ℝ) • y) ⬝ᵥ x := by
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm (B *ᵥ y) x,hs x y hx hy,dotProduct_comm y x]

/-- The kinetic and magnetic fields need only share this one mode.
The squared frequency is normalized to the unit-rate cycle. -/
theorem Weak.weighted_mode_bound (hw : Weak c l B) (hs : LiveSymm B) {f : Field m}
    (hf : f ≠ 0) (hh : 0 < h) (he : C (C f) = (-h) • f) (hm : H c f = h • f) :
    147 * (7-h) ≤ 8 * (28+3*h) * (l*h)^2 := by
  let a := place 0 f
  let b := place 1 (C f)
  let y := place 2 f
  let v := place 3 (C f)
  -- With this mixing coefficient the first two residuals have factor 8h/7.
  let x := a + (2/7 : ℝ) • v
  have ha : Live a := live_mode he hh 0
  have hb : Live b := live_C 1 f
  have hy : Live y := live_mode he hh 2
  have hv : Live v := live_C 3 f
  have hx : Live x := by
    intro j
    rw [show x = a + (2/7 : ℝ) • v from rfl, dotProduct_add, dotProduct_smul,ha j,hv j]
    simp
  have pv : Penalized v := by intro i; norm_num [v,place,Fin.ext_iff]
  have hp : Penalized y := by intro i; norm_num [y,place,Fin.ext_iff]
  have hn : y ⬝ᵥ y = f ⬝ᵥ f := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [y,place,Fin.ext_iff,dotProduct]
  have hc : C (C f) ⬝ᵥ f = -h * (f ⬝ᵥ f) := by rw [he,smul_dotProduct,smul_eq_mul]
  have en : C f ⬝ᵥ C f = h * (f ⬝ᵥ f) := by rw [C_skew,hc]; ring
  have vn : v ⬝ᵥ v = h*(f ⬝ᵥ f) := by
    rw [← en,dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [v,place,Fin.ext_iff,dotProduct]
  have sx : supply x = -(f ⬝ᵥ f) + 4/35 * (h*(f ⬝ᵥ f)) := by
    rw [← en,supply,dotProduct,dotProduct,← Finset.sum_neg_distrib,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num [x,a,v,place,Fin.ext_iff]
    ring
  have sb : supply b = -(h*(f ⬝ᵥ f)) := by norm_num [b,supply_place,en]
  have sy : supply y = 7/5*(f ⬝ᵥ f) := by norm_num [y,supply_place]
  have sv : supply v = 7/5*(h*(f ⬝ᵥ f)) := by norm_num [v,supply_place,en]
  have z : C (m := m) (fun _ => 0) = 0 := by ext; simp [C]
  have zh : H (m := m) c (fun _ => 0) = 0 := by simp [H,z]
  have actions :
      G c x = b + (5/7*h) • y ∧ G c b = (-h) • x + (2/7*h) • v ∧
      G c y = (1+2/7*h) • v - h • x ∧ G c v = (-h) • y := by
    have cv : C ((2/7:ℝ) • C f) = (2/7:ℝ) • C (C f) := by
      funext i; simp [C]; ring
    refine ⟨?_,?_,?_,?_⟩ <;> funext ⟨k,i⟩ <;> fin_cases k <;>
      simp [G,x,a,b,y,v,place,Matrix.cons_val,Fin.ext_iff,he,hm,z,zh,
        show C (fun i => 2/7 * C f i) = (2/7:ℝ) • C (C f) from cv,-neg_smul,sub_eq_add_neg] <;>
      ring
  obtain ⟨gx,gb,gy,gv⟩ := actions
  have tx := hw.test_bound (u := (4:ℝ) • b + (12/7*h) • y) (d := 8/7*h) hx hp
    (by rw [gx]; ext; simp; ring)
  have tb := hw.test_bound (u := (-4*h) • x) (d := 8/7*h) hb pv
    (by rw [gb]; ext; simp; ring)
  have ty := hw.test_bound (u := (4*(1+h/7)) • v - (4*h) • x) (d := 4/7*h) hy pv
    (by rw [gy]; ext; simp; ring)
  have tv := hw.test_bound (u := (-4*h*(1+h/7)) • y) (d := 4/7*h^2) hv hp
    (by rw [gv]; ext; simp; ring)
  simp only [sx,sb,sy,sv,hn,vn,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    offset_symm hs hb hx,offset_symm hs hy hx,offset_symm hs hv hy] at tx tb ty tv
  have ef : 0 < f ⬝ᵥ f := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (f j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  apply le_of_mul_le_mul_right _ (mul_pos hh ef)
  -- Relative weights h, 1, 3h/7 and 3/7 cancel the offset.
  linarith only [mul_nonneg hh.le tx, tb, mul_nonneg hh.le ty,
    tv]

/-- A polynomial lower bound obtained by linearizing the rational one. -/
theorem Weak.linear_mode_bound (hw : Weak c l B) (hs : LiveSymm B) {f : Field m}
    (hf : f ≠ 0) (hh : 0 < h) (he : C (C f) = (-h) • f) (hm : H c f = h • f) :
    588 - 147*h < 128 * (l*h)^2 := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 28+3*h by positivity)
  linarith only [hw.weighted_mode_bound hs hf hh he hm,sq_pos_of_pos hh]

/-- Coarser form for the global quadratic estimate. -/
theorem Weak.mode_bound (hw : Weak c l B) (hs : LiveSymm B) {f : Field m}
    (hf : f ≠ 0) (hh : 0 < h) (he : C (C f) = (-h) • f) (hm : H c f = h • f) :
    294 - 105*h ≤ 64 * (l*h)^2 := by
  linarith only [hw.linear_mode_bound hs hf hh he hm,hh]

/-- On `2*m` sites the weak rate grows at least quadratically, uniformly
in the contrast, even for dense storage with no size constraint. -/
theorem Weak.quadratic_rate (hw : Weak c l B) (hs : LiveSymm B) (hm : 3 ≤ m) :
    147 * (m : ℝ)^4 < 32 * l^2 * π^4 := by
  obtain ⟨f,hf,he,hd⟩ := dark_wave hm
  have hm' : (1 : ℝ) < m := by exact_mod_cast show 1 < m by omega
  have mp : (0 : ℝ) < m := by linarith
  have hp : 0 < π / (m : ℝ) := by positivity
  have hu : π / (m : ℝ) < π := div_lt_self pi_pos hm'
  have hθ := sin_pos_of_pos_of_lt_pi hp hu
  have hh := sq_pos_of_pos hθ
  have hb := hw.mode_bound hs hf hh he (hd c)
  have half : 0 < π/(m:ℝ)/2 := by positivity
  have dbl := sin_two_mul (π/(m:ℝ)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at dbl
  have co := sin_sq_add_cos_sq (π/(m:ℝ)/2)
  have half_sq : sin (π/(m:ℝ))^2 ≤ 4 * sin (π/(m:ℝ)/2)^2 := by
    rw [dbl]
    nlinarith only [congrArg (sin (π/(m:ℝ)/2)^2 * ·) co, sq_nonneg (sin (π/(m:ℝ)/2)^2)]
  have trig : sin (π/(m:ℝ))^4 ≤ (π/(m:ℝ))^4 * (1 - sin (π/(m:ℝ))^2/4)^2 := by
    rw [show sin (π/(m:ℝ))^4 = (2*sin (π/(m:ℝ)/2))^4 * (cos (π/(m:ℝ)/2)^2)^2 by
      rw [dbl]; ring]
    have hp' := sin_pos_of_pos_of_lt_pi half (by linarith only [hu,pi_pos])
    gcongr
    · linarith only [sin_lt half]
    · linarith only [half_sq,co]
  have factor : (1 - sin (π/(m:ℝ))^2/4)^2 < 1 - 5/14*sin (π/m)^2 := by
    nlinarith only [hh,mul_le_mul_of_nonneg_left (sin_sq_le_one (π/(m:ℝ))) hh.le]
  have upper := mul_le_mul_of_nonneg_left trig (show 0 ≤ 64*l^2 by positivity)
  have endpt : 147 < 32*l^2 * (π/(m:ℝ))^4 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (1 - sin (π/(m:ℝ))^2/4))
    linarith only [hb,upper,factor]
  rw [div_pow,← mul_div_assoc] at endpt
  exact (lt_div_iff₀ (by positivity)).mp endpt

/-- A free temporal frequency gives a two-parameter family of necessary
tests. The squared rotation frequency is h(1−t). Scaling both vectors
by h keeps the inequality polynomial, including the zero frequency. -/
theorem Weak.harmonic_bound (hw : Weak c l B) (hs : LiveSymm B) {f : Field m}
    (hf : f ≠ 0) (hh : 0 < h) (he : C (C f) = (-h) • f) (hm : H c f = h • f)
    (t z : ℝ) (ht : t ≤ 1) :
    let q := 1-t
    15*h*(h*(1+q)-7/5*(t^2+q*z^2)) ≤
      16*(l*h)^2*(q*(h-z+t)^2+(q*z-t)^2) := by
  let q := 1-t
  let a := place 0 f
  let b := place 1 (C f)
  let u := place 2 f
  let v := place 3 (C f)
  let x := h • a + z • v
  let y := (4*h) • b - (4*h*t) • u
  let r := (4*h*(h-z+t)) • u
  let w := (16*h*(q*z-t)) • v
  have hx : Live x := by
    intro j
    simp only [x,dotProduct_add,dotProduct_smul,smul_eq_mul,
      show mask j ⬝ᵥ a = 0 from live_mode he hh 0 j,show mask j ⬝ᵥ v = 0 from live_C 3 f j,
      mul_zero,add_zero]
  have hy : Live y := by
    intro j
    simp only [y,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      show mask j ⬝ᵥ u = 0 from live_mode he hh 2 j,show mask j ⬝ᵥ b = 0 from live_C 1 f j,
      mul_zero,sub_zero]
  have hr : Penalized r := by intro i; norm_num [r,u,place,Fin.ext_iff]
  have hw' : Penalized w := by intro i; norm_num [w,v,place,Fin.ext_iff]
  have zero : C (m := m) (fun _ => 0) = 0 := by ext; simp [C]
  have hz : H (m := m) c (fun _ => 0) = 0 := by simp [H,zero]
  have sc (d : ℝ) (g : Field m) : C (fun i => d*g i) = d • C g := by
    ext i; simp [C]; ring
  have sh (d : ℝ) (g : Field m) : H c (fun i => d*g i) = d • H c g := by
    ext i; simp [H,C]; ring
  have gx : (4:ℝ) • G c x = y + (1:ℝ) • r := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G,x,y,r,a,b,u,v,place,Matrix.cons_val,Fin.ext_iff,
      zero,hz,sc,sh,he,hm,-neg_smul] <;> ring
  have gy : (4:ℝ) • G c y = (-(16*h*q)) • x + (1:ℝ) • w := by
    funext ⟨k,i⟩
    fin_cases k <;> simp [G,x,y,w,q,a,b,u,v,place,Matrix.cons_val,Fin.ext_iff,
      zero,hz,sc,sh,he,hm,-neg_smul,← neg_mul] <;> ring
  have hq : 0 ≤ q := sub_nonneg.mpr ht
  have hb := hw.rotation_bound hs (show 0 ≤ 16*h*q by positivity) hx hy hr hw' gx gy
  have en : C f ⬝ᵥ C f = h * (f ⬝ᵥ f) := by
    rw [C_skew,he,smul_dotProduct,smul_eq_mul]; ring
  have un : u ⬝ᵥ u = f ⬝ᵥ f := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [u,place,Fin.ext_iff,dotProduct]
  have vn : v ⬝ᵥ v = C f ⬝ᵥ C f := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [v,place,Fin.ext_iff,dotProduct]
  have sx : supply x = -h^2*(f ⬝ᵥ f) + 7/5*z^2*(C f ⬝ᵥ C f) := by
    simp only [supply,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num [x,a,v,place,Fin.ext_iff]
    ring
  have sy : supply y = -(4*h)^2*(C f ⬝ᵥ C f) + 7/5*(4*h*t)^2*(f ⬝ᵥ f) := by
    simp only [supply,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num [y,b,u,place,Fin.ext_iff]
    ring
  have ef : 0 < f ⬝ᵥ f := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (f j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  simp only [sx,sy,r,w,smul_dotProduct,dotProduct_smul,smul_eq_mul,un,vn,en] at hb
  change 15*h*(h*(1+q)-7/5*(t^2+q*z^2)) ≤ 16*(l*h)^2*(q*(h-z+t)^2+(q*z-t)^2)
  apply le_of_mul_le_mul_right _ (mul_pos hh ef)
  linarith only [hb]

end
end Mhd.Kyp.Hall.Model.Cycle
