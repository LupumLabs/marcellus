import Mhd.Kyp.Hall.Locality.FiniteRate

/-!
# Compression onto the wave unaffected by contrast

Use one normalized magnetic field and its rephased velocity. The four
single-channel copies are orthonormal live states, and the generator
preserves their span at every contrast. The storage may send them out
of this span. Orthogonal projection of that output preserves the exchange
and only reduces the penalty.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Mhd.HallCycle Matrix Real

namespace DarkCompression

variable {m : ℕ} [NeZero (2*m)] {s c l : ℝ} {B : Storage m}

private theorem scale_H (a : ℝ) (v : Field m) : H c (a • v) = a • H c v := by
  ext i
  simp [H,C]
  ring

private theorem normalize {f : Field m} (hf : f ≠ 0) (hs : 0 < s)
    (he : C (C f) = (-s^2) • f) (hd : H c f = s^2 • f) :
    ∃ u v : Field m, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ C u = (-s) • v ∧
      C v = s • u ∧ H c u = s^2 • u := by
  have hp : 0 < f ⬝ᵥ f := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (f j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  let u := (Real.sqrt (f ⬝ᵥ f))⁻¹ • f
  let v := (-s)⁻¹ • C u
  have hu : u ⬝ᵥ u = 1 := by
    rw [show u = _ from rfl,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    field_simp
    rw [sq_sqrt hp.le]
  have cu : C u = (-s) • v := by
    simp only [v,smul_inv_smul₀ (neg_ne_zero.mpr hs.ne')]
  have cv : C v = s • u := by
    unfold v u
    rw [C_scale,C_scale,C_scale,he,smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
  refine ⟨u,v,hu,?_,cu,cv,?_⟩
  · have h := C_skew u v
    rw [cu,cv,dotProduct_smul,hu,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h
    apply mul_left_cancel₀ hs.ne'
    linarith only [h]
  unfold u
  rw [scale_H,hd,smul_comm]

omit [NeZero (2*m)] in
private def row (u v : Field m) (k : Fin 4) : Field m :=
  if k = 0 ∨ k = 2 then u else v

omit [NeZero (2*m)] in
private def embed (u v : Field m) : Matrix (Index m) (Fin 4) ℝ :=
  Matrix.of fun (k,i) j => if k = j then row u v k i else 0

omit [NeZero (2*m)] in
private theorem input (u v : Field m) (x : Fin 4 → ℝ) (k : Fin 4) :
    channel (embed u v *ᵥ x) k = x k • row u v k := by
  funext i
  simp [channel,mulVec,embed,dotProduct,mul_comm]

omit [NeZero (2*m)] in
private theorem output (u v : Field m) (y : State m) (k : Fin 4) :
    (embed u v)ᵀ.mulVec y k = row u v k ⬝ᵥ channel y k := by
  simp only [embed,mulVec,dotProduct,transpose_apply,of_apply,Fintype.sum_prod_type,
    channel,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

variable {u v : Field m}

private theorem live (hs : 0 < s) (cu : C u = (-s) • v) (cv : C v = s • u)
    (x : Fin 4 → ℝ) : Live (embed u v *ᵥ x) := by
  have bal {a : ℝ} {w z : Field m} (ha : a ≠ 0) (he : C w = a • z) : Balanced z := by
    intro p
    have hb := balanced_centered_difference w p
    rw [he] at hb
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    simpa only [Finset.mul_sum,mul_ite,mul_zero,Pi.smul_apply,smul_eq_mul] using hb
  rintro ⟨k,p⟩
  have h : Balanced (row u v k) := by
    unfold row
    split
    · exact bal hs.ne' cv
    exact bal (neg_ne_zero.mpr hs.ne') cu
  have hc : Balanced (channel (embed u v *ᵥ x) k) := by
    rw [input]
    intro q
    simpa only [Finset.mul_sum,mul_ite,mul_zero,Pi.smul_apply,smul_eq_mul] using
      congrArg (x k * ·) (h q)
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simpa [mask,block,ite_mul,ite_and,channel] using hc p

private theorem action (cu : C u = (-s) • v) (cv : C v = s • u) (hu : H c u = s^2 • u)
    (x : Fin 4 → ℝ) : G c (embed u v *ᵥ x) = embed u v *ᵥ modeG s x := by
  have gen (y : State m) :
      channel (G c y) 0 = C (channel y 1) - H c (channel y 2) ∧
      channel (G c y) 1 = C (channel y 0) ∧
      channel (G c y) 2 = C (channel y 3) + H c (channel y 0) ∧
      channel (G c y) 3 = C (channel y 2) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,d,e⟩ := gen (embed u v *ᵥ x)
  funext ⟨k,i⟩
  change channel (G c (embed u v *ᵥ x)) k i = channel (embed u v *ᵥ modeG s x) k i
  fin_cases k <;>
    simp [a,b,d,e,input,row,modeG,Matrix.cons_val,Fin.ext_iff,C_scale,scale_H,cu,cv,hu] <;> ring

omit [NeZero (2*m)] in
private theorem penalty (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (y : State m) (x : Fin 4 → ℝ) (k : Fin 4) :
    (((embed u v)ᵀ *ᵥ y) k - 6/5*x k)^2 ≤
      ∑ i, (y (k,i) - 6/5*(embed u v *ᵥ x) (k,i))^2 := by
  let w := row u v k
  have hw : w ⬝ᵥ w = 1 := by unfold w row; split <;> assumption
  let z := channel y k - (6/5:ℝ) • channel (embed u v *ᵥ x) k
  have eq : ((embed u v)ᵀ *ᵥ y) k - 6/5*x k = w ⬝ᵥ z := by
    rw [output,show z = _ from rfl,dotProduct_sub,input,dotProduct_smul,dotProduct_smul]
    simp only [show row u v k = w from rfl,hw,smul_eq_mul,mul_one]
  have e : z ⬝ᵥ z = ∑ i, (y (k,i) - 6/5*(embed u v *ᵥ x) (k,i))^2 := by
    simp [z,channel,dotProduct,sq]
  rw [eq,← e]
  have h : 0 ≤ (z - (w ⬝ᵥ z) • w) ⬝ᵥ (z - (w ⬝ᵥ z) • w) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hw,dotProduct_comm z w] at h
  linarith only [h]

/-- Every modal input has a live representative with the same energy
and at most the modal performance. No condition on the off-mode storage action is needed. -/
theorem compress (hs : 0 < s) (hsym : LiveSymm B)
    {f : Field m} (hf : f ≠ 0) (he : C (C f) = (-s^2) • f) (hd : H c f = s^2 • f) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm ∧
      ∀ x, ∃ y, Live y ∧ (x ≠ 0 → y ≠ 0) ∧ performance c l B y ≤ modePerformance s l U x := by
  obtain ⟨u,v,hu,hv,cu,cv,hc⟩ := normalize hf hs he hd
  let E := embed u v
  let U := Eᵀ * B * E
  have applyU (x : Fin 4 → ℝ) : U *ᵥ x = Eᵀ *ᵥ B *ᵥ E *ᵥ x := by
    rw [mulVec_mulVec,mulVec_mulVec]
  have pairing (x y : Fin 4 → ℝ) :
      (B *ᵥ E *ᵥ x) ⬝ᵥ (E *ᵥ y) = (U *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,applyU]
  refine ⟨U,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    have h := hsym _ _ (live hs cu cv (Pi.single i 1)) (live hs cu cv (Pi.single j 1))
    rw [dotProduct_comm,pairing,pairing,mulVec_single_one,mulVec_single_one,
      dotProduct_single,dotProduct_single,mul_one,mul_one] at h
    exact h.symm
  intro x
  have en (k : Fin 4) : energy (E *ᵥ x) k = (x k)^2 := by
    have e : row u v k ⬝ᵥ row u v k = 1 := by unfold row; split <;> assumption
    rw [energy,input,smul_dotProduct,dotProduct_smul,e,smul_eq_mul,smul_eq_mul,mul_one,sq]
  refine ⟨E *ᵥ x,live hs cu cv x,?_,?_⟩
  · intro hx e
    apply hx
    ext k
    have h := en k
    rw [e,energy,show channel (0 : State m) k = 0 from rfl,zero_dotProduct] at h
    exact sq_eq_zero_iff.mp h.symm
  rw [performance,supply_energy,en,en,en,en,action cu cv hc,pairing,Finset.sum_add_distrib]
  have p (k : Fin 4) : ((U *ᵥ x) k - 6/5*x k)^2 ≤
      ∑ i, ((B *ᵥ E *ᵥ x) (k,i) - 6/5*(E *ᵥ x) (k,i))^2 := by
    rw [applyU]
    exact penalty hu hv _ _ _
  unfold modePerformance
  linarith only [p 2,p 3]

end DarkCompression

/-- At arbitrary contrast a weak live-symmetric physical storage gives a
symmetric real witness on the lowest dark frequency. -/
theorem weak_mode_of_dark {m : ℕ} (hm : 3 ≤ m) {l : ℝ} (hl : l ∈ weakRates m) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm ∧ ∀ x, 0 ≤ modePerformance (sin (π/m)) l U x := by
  obtain ⟨_,inst,c,B,hsym,hw⟩ := hl
  obtain ⟨f,hf,he,hd⟩ := dark_wave hm
  obtain ⟨U,hs,h⟩ := DarkCompression.compress (l := l) (gap_pos hm) hsym hf he (hd c)
  refine ⟨U,hs,fun x => ?_⟩
  obtain ⟨y,hy,_,hp⟩ := h x
  exact (hw y hy).trans hp

end
end Mhd.Kyp.Hall.Model.Cycle
