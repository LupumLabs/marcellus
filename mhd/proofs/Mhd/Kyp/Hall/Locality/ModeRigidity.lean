import Mhd.Kyp.Hall.Locality.MagneticTransfer

/-!
# Rigidity of magnetic transfer on a low mode

The first mixed magnetic test and a velocity test leave a single
magnetic matrix element. The last velocity test controls the correction
from mixing. Near the sharp rate the resulting lower bound approaches
the affine upper endpoint 7/10.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.RadiusBound
noncomputable section

open Mhd.HallCycle Matrix

variable {m : ℕ} [NeZero (2*m)] {B : Storage m} {l h : ℝ}

def floorGain (l h : ℝ) : ℝ := 7/6 - h/6 - 32/315*(l*h)^2

omit [NeZero (2*m)] in
private theorem symm (hs : LiveSymm B) {x y : State m} (hx : Live x) (hy : Live y) :
    (B *ᵥ x) ⬝ᵥ y = (B *ᵥ y) ⬝ᵥ x := by
  rw [← hs _ _ hx hy,dotProduct_comm]

theorem mode_balanced {f : Field m} (he : C (C f) = (-h) • f) (hh : 0 < h) :
    Balanced f := by
  intro p
  have h0 := balanced_centered_difference (C f) p
  rw [he] at h0
  apply mul_left_cancel₀ (neg_ne_zero.mpr hh.ne')
  rw [mul_zero]
  simpa only [Finset.mul_sum,mul_ite,mul_zero,Pi.smul_apply,smul_eq_mul] using h0

theorem mode_rigidity (hs : LiveSymm B) (hw : Weak 0 l B) {f : Field m}
    (he : C (C f) = (-h) • f) (hh : 0 < h) :
    floorGain l h * (f ⬝ᵥ f) ≤ l*h*((B *ᵥ put 0 f) ⬝ᵥ put 2 f) := by
  let a := put 0 f
  let b := put 1 (C f)
  let y := put 2 f
  let v := put 3 (C f)
  let x := a + (2/7:ℝ) • v
  have hx : Live x := by
    intro k
    rw [show x = a + (2/7:ℝ) • v from rfl,dotProduct_add,dotProduct_smul,
      live (mode_balanced he hh) 0 k,live (balanced_centered_difference f) 3 k]
    simp
  have hb : Live b := live (balanced_centered_difference f) 1
  have hv : Live v := live (balanced_centered_difference f) 3
  have py : Penalized y := by intro i; norm_num [y,put,Fin.ext_iff]
  have pv : Penalized v := by intro i; norm_num [v,put,Fin.ext_iff]
  have en : C f ⬝ᵥ C f = h*(f ⬝ᵥ f) := by
    rw [C_skew,he,smul_dotProduct,smul_eq_mul]
    ring
  have yn : y ⬝ᵥ y = f ⬝ᵥ f := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [y,put,Fin.ext_iff,dotProduct]
  have vn : v ⬝ᵥ v = h*(f ⬝ᵥ f) := by
    rw [← en,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [v,put,Fin.ext_iff,dotProduct]
  have sx : supply x = -(f ⬝ᵥ f) + 4/35*h*(f ⬝ᵥ f) := by
    rw [mul_assoc,← en,supply,dotProduct,dotProduct,← Finset.sum_neg_distrib,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num [x,a,v,put,Fin.ext_iff]
    ring
  have sb : supply b = -(h*(f ⬝ᵥ f)) := by norm_num [b,supply_put,en]
  have sv : supply v = 7/5*(h*(f ⬝ᵥ f)) := by norm_num [v,supply_put,en]
  have gb : G 0 b = (-h) • a := by rw [show b = _ from rfl,(actions (C f)).2.1,he,put_scale]
  have gv : G 0 v = (-h) • y := by rw [show v = _ from rfl,(actions (C f)).2.2.2,he,put_scale]
  have gx : G 0 x = b + (5/7*h) • y := by
    have hz : C (m := m) (fun _ => 0) = 0 := by ext; simp [C]
    have cv : C (fun i => 2/7 * C f i) = (2/7:ℝ) • C (C f) := by
      ext i; simp [C]; ring
    funext ⟨k,i⟩
    fin_cases k <;> simp [G_zero,x,a,b,y,v,put,Matrix.cons_val,Fin.ext_iff,he,cv,hz,
      show C 0 = 0 from hz]
    ring
  have tx := hw.test_bound (u := (4:ℝ) • b + (12/7*h) • y) (d := 8/7*h) hx py
    (by rw [gx]; ext; simp; ring)
  have tb := hw.test_bound (u := (-4*h) • x) (d := 8/7*h) hb pv
    (by rw [gb]; ext; simp [x]; ring)
  have tv := hw.affine _ hv
  have xb : x ⬝ᵥ b = 0 := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [x,a,v,b,put,Fin.ext_iff]
  have xy : x ⬝ᵥ y = 0 := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [x,a,v,y,put,Fin.ext_iff]
  simp only [sx,sb,sv,yn,vn,gv,dotProduct_add,dotProduct_smul,sub_dotProduct,
    smul_mulVec,smul_dotProduct,smul_eq_mul,symm hs hb hx,xb,xy,dotProduct_comm b x] at tx tb tv
  have decomp : (B *ᵥ x) ⬝ᵥ y = (B *ᵥ put 0 f) ⬝ᵥ put 2 f + 2/7*((B *ᵥ v) ⬝ᵥ y) := by
    simp only [x,a,y,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [decomp] at tx
  unfold floorGain
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_nonneg hh.le tx,tb,mul_nonneg hh.le tv]

/-- The low-mode bound also holds for the sum over all translations. -/
theorem mode_transfer (hs : LiveSymm B) (hw : Weak 0 l B) {f : Field m}
    (he : C (C f) = (-h) • f) (hh : 0 < h) :
    (2*m:ℝ)*floorGain l h*(f ⬝ᵥ f) ≤ l*transfer B f := by
  have step (t : Fin (2*m)) :
      floorGain l h*(f ⬝ᵥ f) ≤
        l*h*((B *ᵥ put 0 (shift f t)) ⬝ᵥ put 2 (shift f t)) := by
    rw [← shift_norm f t]
    exact mode_rigidity hs hw (by rw [← shift_C,← shift_C,he]; rfl) hh
  have a := Finset.sum_le_sum (s := Finset.univ) (fun t _ => step t)
  have b : transfer B f = h * pair B 0 2 f f := by
    unfold transfer
    rw [← neg_neg (pair B 0 2 _ _),← pair_C,he]
    have shift_scale (t : Fin (2*m)) :
        shift ((-h) • f) t = (-h) • shift f t := rfl
    simp only [pair,shift_scale,put_scale,dotProduct_smul,smul_eq_mul,← Finset.mul_sum]
    ring
  rw [b,← mul_assoc]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat,← Finset.mul_sum,← pair.eq_def] at a
  linarith only [a]

omit [NeZero (2*m)] in
private theorem pair_repr (B : Storage m) (f g : Field m) :
    pair B 0 2 f g = ∑ i, ∑ j, B (2,i) (0,j) * (shift f j ⬝ᵥ shift g i) := by
  have h (t : Fin (2*m)) :
      (B *ᵥ put 0 (shift f t)) ⬝ᵥ put 2 (shift g t) =
        ∑ i, ∑ j, B (2,i) (0,j) * (shift f j t * shift g i t) := by
    simp only [mulVec,put,shift,dotProduct,Fintype.sum_prod_type,mul_ite,mul_zero,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Finset.sum_mul,mul_assoc,add_comm _ t]
  rw [pair]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [dotProduct,Finset.mul_sum]

theorem transfer_split (B : Storage m) {f g : Field m}
    (horth : ∀ t, (f-g) ⬝ᵥ shift g t = 0) (he : C (C g) = (-h) • g) :
    transfer B f = transfer B (f-g) + transfer B g := by
  have hv (i j : Fin (2*m)) : shift (f-g) j ⬝ᵥ shift g i = 0 := by
    rw [← horth (i-j)]
    apply Fintype.sum_equiv (Equiv.addRight j)
    intro t
    simp [shift,add_assoc]
  have h1 : pair B 0 2 (f-g) (C (C g)) = 0 := by
    rw [pair_repr,he]
    have sc (t : Fin (2*m)) : shift ((-h) • g) t = (-h) • shift g t := rfl
    simp [-neg_smul,sc,dotProduct_smul,hv]
  have h2 : pair B 0 2 (C (C g)) (f-g) = 0 := by
    rw [pair_repr,he]
    have sc (t : Fin (2*m)) : shift ((-h) • g) t = (-h) • shift g t := rfl
    simp [-neg_smul,sc,smul_dotProduct,dotProduct_comm (shift g _),hv]
  rw [pair_C] at h1
  rw [← neg_neg (pair B 0 2 _ _),← pair_C] at h2
  have sub (k : Fin 4) (t : Fin (2*m)) :
      put k (shift (C (f-g)) t) = put k (shift (C f) t) - put k (shift (C g) t) := by
    rw [← put_sub]
    congr 1
    ext i
    simp [shift,C]
    ring
  unfold transfer pair
  unfold pair at h1 h2
  simp only [sub,mulVec_sub,sub_dotProduct,dotProduct_sub,
    Finset.sum_sub_distrib,← pair.eq_def] at h1 h2 ⊢
  linarith only [h1,h2]

/-- The low-frequency excess above 1/2 survives on an arbitrary input
in proportion to the energy of its projection. -/
theorem projected_transfer (hs : LiveSymm B) (hw : Weak 0 l B)
    {f g : Field m} (hf : Balanced f) (horth : ∀ t, (f-g) ⬝ᵥ shift g t = 0)
    (he : C (C g) = (-h) • g) (hh : 0 < h) :
    (m:ℝ)*(f ⬝ᵥ f) + m*(2*floorGain l h-1)*(g ⬝ᵥ g) ≤ l*transfer B f := by
  have hsub : Balanced (f-g) := by
    intro p
    have hw' (i : Fin (2*m)) : (if i.val%2 = p then (f-g) i else 0) =
        (if i.val%2 = p then f i else 0) - (if i.val%2 = p then g i else 0) := by
      split <;> simp
    simp only [hw',Finset.sum_sub_distrib,hf p,mode_balanced he hh p,sub_zero]
  have lo := (weak_transfer hs hw hsub 0).1
  have en := horth 0
  rw [show shift g 0 = g by ext; simp [shift],sub_dotProduct] at en
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm g f] at lo
  rw [transfer_split B horth he,mul_add]
  linarith only [lo,mode_transfer hs hw he hh,congrArg ((m:ℝ)*·) en]

end
end Mhd.Kyp.Hall.Model.Cycle.RadiusBound
