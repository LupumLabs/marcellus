import Mhd.Kyp.Hall.Locality.DefectFrontierDirection

/-!
# Same-radius strict recovery at prescribed Hall contrast

At any real contrast, weak live-symmetric storage at a positive rate gives
strict storage at every larger rate and the original radius. If the
original storage preserves live inputs then the recovered storage does too.
The proof uses the square penalty and the last velocity equation directly,
without translation averaging or a pre-existing strict trial.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle

variable {m R : ℕ} {p : Prop} {B : Storage m} {x : State m}

private def trial (a t : ℝ) (B D : Storage m) :=
  (6/5:ℝ) • (1 : Storage m) + a • offset B + t • D

private def change (a t : ℝ) (B D : Storage m) (x : State m) :=
  let u := offset B *ᵥ x
  let v := D *ᵥ x
  ∑ i : Fin (2*m), (v (2,i) * (2*a*u (2,i) + t*v (2,i)) +
                  v (3,i) * (2*a*u (3,i) + t*v (3,i)))

private theorem trial_charge (a t : ℝ) (B D : Storage m) (x : State m) :
    charge (offset (trial a t B D)) x = a^2 * charge (offset B) x + t * change a t B D x := by
  have he : offset (trial a t B D) = a • offset B + t • D := by
    rw [offset,trial,neg_div,neg_smul]
    abel
  rw [he,charge,charge,change]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,add_mulVec,smul_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [NeZero (2*m)] {c l L : ℝ}

private theorem change_zero (hs : LiveSymm B) (hw : Weak c l B) (hx : Live x)
    (hz : quad (residual c l B) x = 0) (a : ℝ) (D : Storage m) :
    change a 0 B D x = 0 := by
  obtain ⟨u,v⟩ := free hs hw hx hz
  apply Finset.sum_eq_zero
  intro i _
  have h : (offset B *ᵥ x) (2,i) = 0 := congrFun u i
  have k : (offset B *ᵥ x) (3,i) = 0 := congrFun v i
  simp [h,k]

private def slope (c L a : ℝ) (B D : Storage m) (z : ℝ × State m) :=
  4*L*gain c D z.2 - 15/4 * change a z.1 B D z.2

private theorem slope_cont (c L a : ℝ) (B D : Storage m) : Continuous (slope c L a B D) := by
  unfold slope change gain
  simp only [← act]
  fun_prop

private theorem estimate (hs : LiveSymm B) (hw : Weak c l B) (hx : Live x)
    {a : ℝ} (ha : L*a = l) (D : Storage m) (t : ℝ) :
    (1-a^2) * quad (residual c l B) x + t * slope c L a B D (t,x) ≤
      performance c L (trial a t B D) x := by
  have he : performance c L (trial a t B D) x =
      supply x + 4*L*gain c (trial a t B D) x - 15/4 * charge (offset (trial a t B D)) x := by
    simp only [performance,gain,charge,offset,add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,neg_div,neg_mul,← sub_eq_add_neg]
  have hg : gain c (trial a t B D) x = a * gain c B x + t * gain c D x := by
    simp only [gain,trial,offset,add_mulVec,smul_mulVec,one_mulVec,add_dotProduct,smul_dotProduct,
      smul_eq_mul,generator_orthogonal]
    ring
  have h := mul_le_mul_of_nonneg_left (weak_quad hs hw hx) (sq_nonneg a)
  rw [residual_quad c l hs hx] at h
  rw [he,hg,trial_charge,residual_quad c l hs hx,slope]
  linarith only [h,congrArg (fun u => u * gain c B x) ha]

theorem scale_performance (c L d : ℝ) (B : Storage m) (x : State m) :
    performance c L B (d • x) = d^2 * performance c L B x := by
  have hs : supply (d • x) = d^2 * supply x := by
    rw [supply,supply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [performance,performance,← act,← act,hs,mulVec_smul,mulVec_smul,
    smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,Pi.smul_apply,mul_left_comm (6/5:ℝ) d,← mul_sub,
    mul_pow,← mul_add,← Finset.mul_sum]
  ring

/-- The preservation flag is unchanged. In both cases the original physical
radius and prescribed contrast are retained. -/
theorem recover (hm : 3 ≤ m) (hb : Local p R B) (hw : Weak c l B)
    (hl : 0 < l) (hL : l < L) : ∃ U : Storage m, Local p R U ∧ Strict c L U := by
  obtain ⟨D,hd,h⟩ := direction hm hb hw
  have hpos := hl.trans hL
  let a := l/L
  have ha : L*a = l := mul_div_cancel₀ _ hpos.ne'
  have ha' : 0 < 1-a^2 := by
    have h₀ : 0 < a := div_pos hl hpos
    have h₁ : a < 1 := (div_lt_one hpos).mpr hL
    nlinarith
  let f := fun x => (1-a^2) * quad (residual c l B) x
  have hf : Continuous f := by unfold f quad; fun_prop
  obtain ⟨t,_,ht⟩ := perturb (compact_unit m) hf (slope_cont c L a B D)
    (fun x hx => mul_nonneg ha'.le (nonneg hb.symm hw hx.2)) (by
      intro x hx he
      have hz := (mul_eq_zero.mp he).resolve_left ha'.ne'
      rw [slope,change_zero hb.symm hw hx.2 hz,mul_zero,sub_zero]
      exact mul_pos (by positivity) (h x hx hz))
  have hu : Local p R (trial a t B D) :=
    ((local_one.scale _).add ((hb.add (local_one.scale _)).scale _)).add (hd.scale _)
  refine ⟨_,hu,fun x hx hn => ?_⟩
  have hy : ‖x‖⁻¹ • x ∈ unitLive m := ⟨by simp [norm_smul,hn],(liveSpace m).smul_mem _ hx⟩
  have hp := (ht _ hy).trans_le (estimate hb.symm hw hy.2 ha D t)
  rw [scale_performance] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier

namespace Mhd.Kyp.Hall.Model.Cycle

open Mhd.HallCycle DefectFrontier

variable {m R : ℕ} [NeZero (2*m)] {B : Storage m} {c l L : ℝ}

/-- A weak witness at positive rate, even one leaking out of the live subspace,
can be made strict at any larger rate without changing its radius. -/
theorem Weak.strict_same_radius (hw : Weak c l B) (hm : 3 ≤ m)
    (hr : Radius R B) (hs : LiveSymm B) (hl : 0 < l) (hL : l < L) :
    ∃ U : Storage m, Radius R U ∧ LiveSymm U ∧ Strict c L U := by
  obtain ⟨U,hu,h⟩ := recover (p := False) hm ⟨hr,hs,False.elim⟩ hw hl hL
  exact ⟨U,hu.radius,hu.symm,h⟩

/-- For preserving witnesses, the same construction retains preservation
and gives the open storage window at the new rate. -/
theorem Weak.admissible_same_radius (hw : Weak c l B) (hm : 3 ≤ m)
    (hr : Radius R B) (hs : LiveSymm B) (hp : Preserves B) (hl : 0 < l) (hL : l < L) :
    ∃ U : Storage m, Radius R U ∧ Admissible U ∧ Strict c L U := by
  obtain ⟨U,hu,h⟩ := recover (p := True) hm ⟨hr,hs,fun _ => hp⟩ hw hl hL
  exact ⟨U,hu.radius,h.weak.admissible_iff.mpr ⟨hu.invariant trivial,hu.symm⟩,h⟩

end Mhd.Kyp.Hall.Model.Cycle
