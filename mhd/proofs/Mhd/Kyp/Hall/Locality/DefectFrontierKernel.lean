import Mhd.Kyp.Hall.Locality.DefectFrontierAction

/-!
# Contact directions of the affine Hall residual

At a contact, symmetric multiplication by the last velocity projection
produces an exchange proportional to the last velocity energy. A nearest
neighbor correction then detects the last magnetic channel. Neither
argument requires a sign on the contrast.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle

variable {m R : ℕ} {p : Prop} {A B : Storage m} {x y : State m}

def offset (B : Storage m) := B + (-6/5 : ℝ) • (1 : Storage m)

def charge (B : Storage m) (x : State m) :=
  ∑ i : Fin (2*m), (((B *ᵥ x) (2,i))^2 + ((B *ᵥ x) (3,i))^2)

theorem charge_nonneg (B : Storage m) (x : State m) : 0 ≤ charge B x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

def quad (A : Storage m) (x : State m) := (A *ᵥ x) ⬝ᵥ x

private theorem polar (hs : LiveSymm A) (ha : ∀ u, Live u → 0 ≤ quad A u)
    (hx : Live x) (hy : Live y) (hz : quad A x = 0) : (A *ᵥ x) ⬝ᵥ y = 0 := by
  let b := (A *ᵥ x) ⬝ᵥ y
  let d := quad A y
  have h := ha ((d+1) • x + (-b) • y)
    ((liveSpace m).add_mem ((liveSpace m).smul_mem _ hx) ((liveSpace m).smul_mem _ hy))
  have hw : (A *ᵥ y) ⬝ᵥ x = b := by rw [dotProduct_comm,hs x y hx hy]
  unfold quad at h hz
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,hz,hw] at h
  change b = 0
  by_contra hn
  have hd : 0 ≤ d := ha y hy
  have h' : (A *ᵥ y) ⬝ᵥ y = d := rfl
  rw [h',show (A *ᵥ x) ⬝ᵥ y = b from rfl] at h
  linarith only [h,sq_pos_of_ne_zero hn,mul_nonneg hd (sq_nonneg b)]

def last : Storage m := weight ![0,0,0,1]

theorem local_last : Local p R (last : Storage m) := local_weight _

private theorem last_quad (x : State m) : quad last x = energy x 3 := by
  rw [quad,dot_channels]
  simp [last,energy,weight_apply,Matrix.cons_val]

private theorem last_zero (hz : energy x 3 = 0) : last *ᵥ x = 0 := by
  have h : channel x 3 = 0 := by
    by_contra hn
    exact (Window.positive hn).ne' hz
  funext ⟨k,i⟩
  change channel (last *ᵥ x) k i = 0
  rw [last,weight_apply]
  fin_cases k <;> simp [h,Matrix.cons_val]

def cost : Storage m := weight ![-1,-1,7/5,7/5]

private theorem cost_quad (x : State m) : quad cost x = supply x := by
  rw [quad,dot_channels,supply_energy]
  simp only [cost,weight_apply,smul_dotProduct,smul_eq_mul,Matrix.cons_val,energy]
  ring

variable [NeZero (2*m)] {c l : ℝ}

def residual (c l : ℝ) (B : Storage m) := cost + (2*l) • comm c (offset B)

def gain (c : ℝ) (A : Storage m) (x : State m) := (A *ᵥ x) ⬝ᵥ G c x

theorem Local.residual (a : Local p R B) (c l : ℝ) : Local p (R+2) (residual c l B) :=
  (local_weight _).add (((a.add (local_one.scale _)).comm c).scale _)

theorem residual_quad (c l : ℝ) (hs : LiveSymm B) (hx : Live x) :
    quad (residual c l B) x = supply x + 4*l*gain c B x := by
  rw [residual,quad,add_mulVec,add_dotProduct,← quad,cost_quad,smul_mulVec,
    smul_dotProduct,smul_eq_mul,comm_pair]
  simp only [offset,add_mulVec,smul_mulVec,one_mulVec,add_dotProduct,smul_dotProduct,
    smul_eq_mul,dotProduct_comm (B *ᵥ G c x),hs x _ hx (Window.generator_live c x),
    dotProduct_comm (G c x) x,generator_orthogonal,gain]
  ring

theorem weak_quad (hs : LiveSymm B) (hw : Weak c l B) (hx : Live x) :
    15/4 * charge (offset B) x ≤ quad (residual c l B) x := by
  rw [residual_quad c l hs hx]
  have h := hw x hx
  rw [performance,sub_nonneg] at h
  simpa only [charge,offset,gain,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,neg_div,neg_mul,← sub_eq_add_neg] using h

theorem nonneg (hs : LiveSymm B) (hw : Weak c l B) (hx : Live x) :
    0 ≤ quad (residual c l B) x :=
  (mul_nonneg (by norm_num) (charge_nonneg _ _)).trans (weak_quad hs hw hx)

theorem free (hs : LiveSymm B) (hw : Weak c l B) (hx : Live x)
    (hz : quad (residual c l B) x = 0) :
    channel (offset B *ᵥ x) 2 = 0 ∧ channel (offset B *ᵥ x) 3 = 0 := by
  have h := weak_quad hs hw hx
  have he : charge (offset B) x = 0 := by linarith only [h,hz,charge_nonneg (offset B) x]
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp he
  constructor <;> funext i
  · exact sq_eq_zero_iff.mp (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)
      |>.mp (ht i (Finset.mem_univ i))).1
  exact sq_eq_zero_iff.mp (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)
    |>.mp (ht i (Finset.mem_univ i))).2

def tilt (l : ℝ) (B : Storage m) := (-l) • jordan (offset B) last

omit [NeZero (2*m)] in
theorem Local.tilt (hb : Local p R B) (l : ℝ) : Local p R (tilt l B) := by
  apply Local.scale
  apply (hb.add (local_one.scale _)).jordan local_last
  intro u v
  rw [dot_channels,dot_channels (last *ᵥ u)]
  simp only [last,weight_apply,dotProduct_smul,smul_dotProduct]

theorem local_turn (hr : 1 ≤ R) (c : ℝ) : Local p R (comm (m := m) c last) :=
  ⟨fun i j h => last_radius c i j (hr.trans_lt h),
    ((local_last (p := p) (R := 0)).comm c).symm,
    ((local_last (p := p) (R := 0)).comm c).invariant⟩

/-- The exchange from the on-site tilt is exactly seven tenths of the
last velocity energy at every affine contact. -/
theorem first_gain (hb : Local p R B) (hw : Weak c l B) (hx : Live x)
    (hz : quad (residual c l B) x = 0) :
    gain c (tilt l B) x = 7/10 * energy x 3 := by
  have hv := (local_last (p := True) (R := 0)).invariant trivial _ hx
  have h := polar (hb.residual c l).symm (fun _ => nonneg hb.symm hw) hx hv hz
  obtain ⟨b,a⟩ := free hb.symm hw hx hz
  have e : last *ᵥ (offset B *ᵥ x) = 0 := last_zero (by simp [energy,a])
  have f : (offset B *ᵥ x) ⬝ᵥ G c (last *ᵥ x) = 0 := by
    have hz' : channel (G c (offset B *ᵥ x)) 3 = 0 := by
      change C (channel (offset B *ᵥ x) 2) = 0
      rw [b]
      ext i
      simp [C]
    rw [← neg_eq_zero,← skew,dot_channels,hz']
    simp [last,weight_apply,Matrix.cons_val]
  have g : (cost *ᵥ x) ⬝ᵥ (last *ᵥ x) = 7/5 * energy x 3 := by
    rw [dot_channels]
    simp [cost,last,weight_apply,Matrix.cons_val,energy]
  rw [residual,add_mulVec,add_dotProduct,smul_mulVec,smul_dotProduct,smul_eq_mul,
    comm_pair,g,f,add_zero] at h
  have ho : LiveSymm (offset B) := (hb.add (local_one.scale _)).symm
  rw [gain,tilt,jordan,smul_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,e,
    add_zero,smul_dotProduct,smul_eq_mul,← ho _ _ hv (Window.generator_live c x),
    dotProduct_comm (last *ᵥ x)]
  linarith only [h]

theorem second_gain (hv : energy x 3 = 0) (c : ℝ) :
    gain c (comm c last) x = energy (G c x) 3 := by
  rw [gain,comm_pair,last_zero hv,zero_dotProduct,add_zero,← quad,last_quad]

theorem final_gain (hm : 3 ≤ m) (hs : LiveSymm B) (hx : Live x) (hn : x ≠ 0)
    (hz : quad (residual c l B) x = 0) (hv : energy x 3 = 0) (hd : energy (G c x) 3 = 0) :
    0 < l * gain c B x := by
  have hh : energy x 2 = 0 := by
    by_contra h
    have hm' : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
    have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi/m by positivity)
      (div_lt_self Real.pi_pos hm')
    have hn' : channel x 2 ≠ 0 := by
      intro he
      apply h
      simp [energy,he]
    have he : 0 < energy (G c x) 3 :=
      (mul_pos (sq_pos_of_pos hpos) (Window.positive hn')).trans_le
        (poincare hm (balanced_channel hx 2))
    exact he.ne' hd
  have h := Window.positive hn
  rw [dot_channels] at h
  rw [residual_quad c l hs hx,supply_energy] at hz
  unfold energy at hz hh hv
  linarith only [hz,hh,hv,h]

/-- A pair of velocity impulses on one parity excludes a pointwise
storage at any contrast. -/
theorem positive_radius (hm : 3 ≤ m) (hr : Radius R B) (hw : Weak c l B) : 1 ≤ R := by
  by_contra! hn
  let i : Fin (2*m) := ⟨0,by omega⟩
  let j : Fin (2*m) := ⟨2,by omega⟩
  let x : State m := Pi.single (1,i) 1 - Pi.single (1,j) 1
  have hx : Live x := by
    intro b
    simp [x,dotProduct_sub,mask,block,i,j]
    exact sub_self _
  have hp : 0 < energy x 1 := by
    apply Window.positive
    intro h
    have := congrFun h i
    simp [channel,x,i,j] at this
  have he (a : Fin 4) (ha : a ≠ 1) : channel x a = 0 := by
    ext t
    simp [channel,x,ha]
  have hs : supply x < 0 := by
    rw [supply_energy]
    have e (a : Fin 4) (ha : a ≠ 1) : energy x a = 0 := by simp [energy,he a ha]
    rw [e 0 (by decide),e 2 (by decide),e 3 (by decide)]
    linarith
  have hg : G c x = fun (a,t) => if a = 0 then C (channel x 1) t else 0 := by
    have v (a : Fin 4) (t : Fin (2*m)) (ha : a ≠ 1) : x (a,t) = 0 := congrFun (he a ha) t
    funext ⟨a,t⟩
    fin_cases a <;> simp [G,C,H,Matrix.cons_val,channel,v,Fin.ext_iff]
  have hflip (t : Fin (2*m)) : (t+1).val%2 ≠ t.val%2 := by
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m),
      show (1 : Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by omega)]
    omega
  have hx' (t : Fin (2*m)) (ht : t.val%2 ≠ 0) : channel x 1 t = 0 := by
    have ti : t ≠ i := by rintro rfl; exact ht (by norm_num [i])
    have tj : t ≠ j := by rintro rfl; exact ht (by norm_num [j])
    simp [x,channel,ti,tj]
  have hz : (B *ᵥ x) ⬝ᵥ G c x = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a,t⟩ _
    by_cases ht : t.val%2 = 0
    · have h₁ := hflip t
      have h₂ := hflip (t-1)
      rw [sub_add_cancel] at h₂
      simp [hg,C,hx' _ (show (t+1).val%2 ≠ 0 by omega),hx' _ (show (t-1).val%2 ≠ 0 by omega)]
    have hi : R < distance (m := m) (a,t) (1,i) := by simp only [distance,i]; omega
    have hj : R < distance (m := m) (a,t) (1,j) := by simp only [distance,j]; omega
    simp [x,mulVec_sub,hr _ _ hi,hr _ _ hj]
  have h := hw.affine x hx
  rw [smul_mulVec,smul_dotProduct,hz,smul_zero,mul_zero,add_zero] at h
  exact hs.not_ge h

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
