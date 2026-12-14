import Mhd.Kyp.Hall.Locality.Green
import Mathlib.Tactic.FieldSimp

/-!
# Average magnetic transfer at finite rate

Test all translates of an arbitrary balanced field. The centered difference
then moves between the two slots of the averaged storage pairing by skew
symmetry, even for site-dependent storage. The penalty also controls the
pairing of the undifferentiated fields.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.RadiusBound
noncomputable section

open Mhd.HallCycle Matrix

variable {m : ℕ} [NeZero (2*m)] {B : Storage m} {l : ℝ}

def shift (f : Field m) (t : Fin (2*m)) : Field m := fun i => f (i+t)

omit [NeZero (2*m)] in
def put (a : Fin 4) (f : Field m) : State m :=
  fun (k,i) => if a = k then f i else 0

def pair (B : Storage m) (a b : Fin 4) (f g : Field m) : ℝ :=
  ∑ t, (B *ᵥ put a (shift f t)) ⬝ᵥ put b (shift g t)

theorem shift_C (f : Field m) (t : Fin (2*m)) :
    shift (C f) t = C (shift f t) := by
  ext i
  simp only [shift,C,add_right_comm i t,sub_add_eq_add_sub]

theorem shift_balanced {f : Field m} (hf : Balanced f) (t : Fin (2*m)) :
    Balanced (shift f t) := by
  intro p
  by_cases hp : p < 2
  · conv_rhs => rw [← hf ((p + t.val)%2)]
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
    intro i
    have hv : (i+t).val % 2 = (i.val + t.val) % 2 := by
      rw [Fin.val_add,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
    have h : i.val%2 = p ↔ (i+t).val%2 = (p+t.val)%2 := by omega
    simp [shift,h]
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (by omega)

omit [NeZero (2*m)] in
theorem live {f : Field m} (hf : Balanced f) (a : Fin 4) : Live (put a f) := by
  rintro ⟨k,p⟩
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [put, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hk : a = k
  · subst k
    simpa [mask,block,ite_mul] using hf p
  simp [mask,block,hk]

omit [NeZero (2*m)] in
theorem put_sub (a : Fin 4) (f g : Field m) :
    put a (f-g) = put a f - put a g := by
  funext ⟨k,i⟩
  by_cases h : a = k <;> simp [put,h]

omit [NeZero (2*m)] in
theorem put_scale (a : Fin 4) (f : Field m) (d : ℝ) :
    put a (d • f) = d • put a f := by
  funext ⟨k,i⟩
  simp [put,mul_ite]

theorem pair_C (B : Storage m) (a b : Fin 4) (f g : Field m) :
    pair B a b f (C g) = -pair B a b (C f) g := by
  have diff (v : Field m) (k : Fin 4) (t : Fin (2*m)) :
      put k (shift (C v) t) = (1/2:ℝ) •
        (put k (shift v (t+1)) - put k (shift v (t-1))) := by
    rw [← put_sub,← put_scale]
    congr 1
    ext i
    simp [C,shift,← add_assoc,← add_sub_assoc]
    ring
  have plus :
      (∑ t, (B *ᵥ put a (shift f t)) ⬝ᵥ put b (shift g (t+1))) =
        ∑ t, (B *ᵥ put a (shift f (t-1))) ⬝ᵥ put b (shift g t) := by
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro i
    simp
  have minus :
      (∑ t, (B *ᵥ put a (shift f t)) ⬝ᵥ put b (shift g (t-1))) =
        ∑ t, (B *ᵥ put a (shift f (t+1))) ⬝ᵥ put b (shift g t) := by
    apply Fintype.sum_equiv (Equiv.subRight 1)
    intro i
    simp
  simp only [pair,diff,mulVec_smul,mulVec_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_sub,sub_dotProduct,← Finset.mul_sum,Finset.sum_sub_distrib,
    plus,minus]
  ring

private theorem pair_flip (hs : LiveSymm B) (a b : Fin 4) {f g : Field m}
    (hf : Balanced f) (hg : Balanced g) : pair B a b f g = pair B b a g f := by
  apply Finset.sum_congr rfl
  intro t _
  rw [← hs _ _ (live (shift_balanced hf t) a) (live (shift_balanced hg t) b),dotProduct_comm]

theorem shift_norm (f : Field m) (t : Fin (2*m)) :
    shift f t ⬝ᵥ shift f t = f ⬝ᵥ f :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

omit [NeZero (2*m)] in
theorem supply_put (a : Fin 4) (f : Field m) :
    supply (put a f) = (if a.val < 2 then -1 else 7/5) * (f ⬝ᵥ f) := by
  unfold supply dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases a <;> norm_num [put, Fin.ext_iff, sq]

theorem actions (f : Field m) :
    G 0 (put 0 f) = put 1 (C f) - put 2 (C (C f)) ∧
    G 0 (put 1 f) = put 0 (C f) ∧
    G 0 (put 2 f) = put 3 (C f) + put 0 (C (C f)) ∧
    G 0 (put 3 f) = put 2 (C f) := by
  have hz : C (m := m) (fun _ => 0) = 0 := by ext; simp [C]
  refine ⟨?_,?_,?_,?_⟩ <;> funext ⟨k,i⟩ <;> fin_cases k <;>
    simp [G_zero,put,Matrix.cons_val,Fin.ext_iff,hz,show C 0 = 0 from hz]

/-- The transfer uses the magnetic cross block on differentiated inputs.
We retain the sum over translations, so a unit transfer has size `2*m`. -/
def transfer (B : Storage m) (f : Field m) : ℝ := pair B 0 2 (C f) (C f)

private theorem trace_bound (hs : LiveSymm B) (ha : Affine 0 (l • B)) {f : Field m}
    (hf : Balanced f) (d : ℝ)
    (hx : ∀ u : Field m, Balanced u →
      0 ≤ -(u ⬝ᵥ u) + 4*l*((B *ᵥ put 0 u) ⬝ᵥ G 0 (put 0 u)) -
        l*d*((B *ᵥ put 0 u) ⬝ᵥ put 2 u) + (l*d)^2/15*(u ⬝ᵥ u)) :
    (2*m:ℝ)*(2-(l*d)^2/15)*(f ⬝ᵥ f) + l*d*pair B 0 2 f f ≤ 4*l*transfer B f ∧
    4*l*transfer B f ≤ (2*m:ℝ)*(14/5)*(f ⬝ᵥ f) := by
  have lo (u : Field m) (hu : Balanced u) :
      0 ≤ -(u ⬝ᵥ u) - (u ⬝ᵥ u) + (l*d)^2/15*(u ⬝ᵥ u) +
        4*l*((B *ᵥ put 0 u) ⬝ᵥ put 1 (C u)) - 4*l*((B *ᵥ put 0 u) ⬝ᵥ put 2 (C (C u))) -
        l*d*((B *ᵥ put 0 u) ⬝ᵥ put 2 u) + 4*l*((B *ᵥ put 1 u) ⬝ᵥ put 0 (C u)) := by
    have h := hx u hu
    have k := ha _ (live hu 1)
    rw [(actions u).1,dotProduct_sub] at h
    norm_num [(actions u).2.1,supply_put,smul_mulVec,smul_dotProduct] at k
    linarith only [h,k]
  have hi (u : Field m) (hu : Balanced u) :
      0 ≤ 14/5*(u ⬝ᵥ u) +
        4*l*((B *ᵥ put 2 u) ⬝ᵥ put 3 (C u)) + 4*l*((B *ᵥ put 2 u) ⬝ᵥ put 0 (C (C u))) +
        4*l*((B *ᵥ put 3 u) ⬝ᵥ put 2 (C u)) := by
    have h := ha _ (live hu 2)
    have k := ha _ (live hu 3)
    norm_num [(actions u).2.2.1,(actions u).2.2.2,supply_put,smul_mulVec,smul_dotProduct,
      dotProduct_add] at h k
    linarith only [h,k]
  have a := Finset.sum_nonneg (s := Finset.univ) fun t _ => lo _ (shift_balanced hf t)
  have b := Finset.sum_nonneg (s := Finset.univ) fun t _ => hi _ (shift_balanced hf t)
  simp only [← shift_C,shift_norm,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← pair.eq_def] at a b
  have h := balanced_centered_difference f
  rw [pair_C B 0 1,pair_C B 0 2,pair_flip hs 0 1 h hf] at a
  rw [pair_C B 2 3,pair_C B 2 0,pair_flip hs 2 3 h hf,pair_flip hs 2 0 h h] at b
  unfold transfer
  constructor <;> linarith only [a,b]

theorem affine_transfer (hs : LiveSymm B) (ha : Affine 0 B) {f : Field m} (hf : Balanced f) :
    (m:ℝ)*(f ⬝ᵥ f) ≤ transfer B f ∧ transfer B f ≤ 7/5*m*(f ⬝ᵥ f) := by
  obtain ⟨a,b⟩ := trace_bound (l := 1) hs (by simpa) hf 0 (by
    intro u hu
    simpa [supply_put] using ha _ (live hu 0))
  constructor <;> linarith only [a,b]

theorem weak_transfer (hs : LiveSymm B) (hw : Weak 0 l B) {f : Field m} (hf : Balanced f)
    (d : ℝ) :
    (2*m:ℝ)*(2-(l*d)^2/15)*(f ⬝ᵥ f) + l*d*pair B 0 2 f f ≤ 4*l*transfer B f ∧
    4*l*transfer B f ≤ (2*m:ℝ)*(14/5)*(f ⬝ᵥ f) := by
  refine trace_bound hs hw.affine hf d ?_
  intro u hu
  have h := hw.test_bound (d := d) (u := (4:ℝ) • G 0 (put 0 u) - d • put 2 u)
    (live hu 0) (r := put 2 u) (by intro i; norm_num [put,Fin.ext_iff]) (sub_add_cancel _ _).symm
  have cross : put 0 u ⬝ᵥ put 2 u = 0 := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [put,Fin.ext_iff]
  have norm : put 2 u ⬝ᵥ put 2 u = u ⬝ᵥ u := by
    rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_four]
    norm_num [put,Fin.ext_iff,dotProduct]
  norm_num [supply_put,dotProduct_sub,dotProduct_smul,sub_dotProduct,smul_dotProduct,
    generator_orthogonal,cross,norm] at h
  linarith only [h]

variable {R : ℕ}

omit [NeZero (2*m)] in
private theorem distance_shift (i j t : Fin (2*m)) :
    distance (m := m) (2,i+t) (0,j+t) = distance (m := m) (2,i) (0,j) := by
  have hv (a : Fin (2*m)) :
      (a+t).val = a.val + t.val ∨ (a+t).val + 2*m = a.val + t.val := by
    rw [Fin.val_add]
    by_cases h : a.val + t.val < 2*m
    · exact .inl (Nat.mod_eq_of_lt h)
    right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have arith (a b c d s : ℕ) (ha : a < 2*m) (hb : b < 2*m)
      (hc : c < 2*m) (hd : d < 2*m)
      (he : c = a + s ∨ c + 2*m = a + s) (hf : d = b + s ∨ d + 2*m = b + s) :
      min (c-d+(d-c)) (2*m-(c-d+(d-c))) = min (a-b+(b-a)) (2*m-(a-b+(b-a))) := by
    rcases he with he|he <;> rcases hf with hf|hf <;> omega
  exact arith _ _ _ _ _ i.isLt j.isLt (i+t).isLt (j+t).isLt (hv i) (hv j)

/-- Spatial separation is imposed on the two differentiated probes. -/
def Apart (R : ℕ) (u v : Field m) : Prop :=
  ∀ i j, C u i ≠ 0 → C v j ≠ 0 → R < distance (m := m) (2,i) (0,j)

private theorem separated (hr : Radius R B) {u v : Field m} (h : Apart R u v) :
    pair B 0 2 (C u) (C v) = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  simp only [mulVec,dotProduct,put,Fintype.sum_prod_type,mul_ite,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : C v (i+t) = 0
  · simp [shift,hi]
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : C u (j+t) = 0
  · simp [shift,hj]
  have hdist := h _ _ hj hi
  rw [distance_shift] at hdist
  have rev : distance (m := m) (2,i) (0,j) = distance (m := m) (2,j) (0,i) := by
    simp only [distance,add_comm]
  rw [hr (2,i) (0,j) (by rwa [rev]),zero_mul]

theorem equal_transfer (hr : Radius R B) {u v f g : Field m} (h : Apart R u v)
    (hf : C f = C u - C v) (hg : C g = C u + C v) : transfer B f = transfer B g := by
  have rev : Apart R v u := by
    intro i j hi hj
    simpa only [distance,add_comm] using h j i hj hi
  have a := separated hr h
  have b := separated hr rev
  have sub (w z : Field m) (k : Fin 4) (t : Fin (2*m)) :
      put k (shift (w-z) t) = put k (shift w t) - put k (shift z t) :=
    put_sub k (shift w t) (shift z t)
  have add (w z : Field m) (k : Fin 4) (t : Fin (2*m)) :
      put k (shift (w+z) t) = put k (shift w t) + put k (shift z t) := by
    funext ⟨j,i⟩
    by_cases e : k = j <;> simp [put,shift,e]
  unfold transfer pair
  simp only [hf,hg,sub,add,mulVec_add,mulVec_sub,add_dotProduct,
    sub_dotProduct,dotProduct_add,dotProduct_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← pair.eq_def,a,b,sub_zero,zero_sub,add_zero,zero_add,sub_neg_eq_add]

/-- If two fields have identical transfer, the field with larger energy
requires additional rate. The cost grows with its primitive's energy. -/
theorem transfer_rate (hs : LiveSymm B) (hw : Weak 0 l B)
    {f g u : Field m} (hf : Balanced f) (hg : Balanced g) (hu : Balanced u)
    (hprim : C g = f) (he : transfer B f = transfer B u) (hp : 0 < f ⬝ᵥ f) :
    15 * (g ⬝ᵥ g)^2 ≤ 32 * l^2 * (f ⬝ᵥ f) * (7/5 * (u ⬝ᵥ u) - (f ⬝ᵥ f)) := by
  have hm : 0 < (m:ℝ) := by
    have h : 2*m ≠ 0 := NeZero.ne _
    exact_mod_cast show 0 < m by omega
  have hl : l ≠ 0 := by
    intro h
    have a := (weak_transfer hs hw hf 0).1
    rw [h] at a
    linarith only [a,mul_pos hm hp]
  have hp' : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let d := 15*(g ⬝ᵥ g)/(4*l^2*(f ⬝ᵥ f))
  have hd : 0 ≤ d := by unfold d; positivity
  have a := (weak_transfer hs hw hf d).1
  have b := (weak_transfer hs hw hg 0).1
  have c := (weak_transfer hs hw hu 0).2
  rw [he] at a
  rw [transfer,hprim] at b
  have aux : d*(g ⬝ᵥ g) ≤ 28/5*(u ⬝ᵥ u) - 4*(f ⬝ᵥ f) +
      2*(l*d)^2/15*(f ⬝ᵥ f) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [a,c,mul_le_mul_of_nonneg_left b hd]
  unfold d at aux
  field_simp at aux
  rw [div_le_div_iff_of_pos_right (sq_pos_of_ne_zero hl)] at aux
  linarith only [aux]

end
end Mhd.Kyp.Hall.Model.Cycle.RadiusBound
