import Mhd.Kyp.Hall.Locality.PhysicalAffineHops
import Mhd.Kyp.Hall.Locality.SampledTransfer

/-!
# Extracting four ordinary polynomials

Folding a displacement at the antipode preserves the even entries and
changes the sign of the odd ones. The resulting degrees use the physical
distance before any live-space restriction.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Matrix Mhd.HallCycle RadiusBound Polynomial Sampled

variable {m R : ℕ} [NeZero (2*m)] {K : Kernel m}

/-- Every cosine sample occurs in every orthogonal wave basis. -/
theorem sample_mode (w : Waves m) (hm : 3 ≤ m) (k : Fin (m/2)) :
    ∃ i, w.s i ≠ 0 ∧ w.s i^2 = gap (m := m) k := by
  obtain ⟨v,hv,e⟩ := gap_eigen hm k
  obtain ⟨i,hi⟩ : ∃ i, w.f i ⬝ᵥ v ≠ 0 := by
    by_contra! h
    have hz : w.basis 0 *ᵥ v = 0 := by
      funext i
      simpa [Waves.basis,mulVec] using h i
    apply hv
    rw [← one_mulVec v,← _root_.mul_eq_one_comm.mp (w.orthogonal 0),
      ← mulVec_mulVec,hz,mulVec_zero]
  have f := w.magnetic_C i (Cycle.C v)
  rw [e,w.velocity_C,dotProduct_smul,smul_eq_mul] at f
  have he : w.s i^2 = gap (m := m) k := by
    apply mul_right_cancel₀ hi
    linarith only [f]
  refine ⟨i,?_,he⟩
  intro h
  have hp := gap_pos (m := m) k
  rw [h] at he
  linarith only [he,hp]

private def evenPoly (v : Field m) :=
  ∑ t, Polynomial.C (v t) * even (dist t/2)

private def oddPoly (v : Field m) :=
  ∑ t, Polynomial.C (v t * orient t) * odd (dist t/2)

private theorem even_degree (hr : Local R K) (a b : Fin 4) :
    2*(evenPoly (K a b)).natDegree ≤ R := by
  suffices (evenPoly (K a b)).natDegree ≤ R/2 by omega
  apply natDegree_sum_le_of_forall_le
  intro t _
  by_cases h : R < dist t
  · rw [dist_eq a b] at h
    simp [hr a b _ h]
  exact (natDegree_C_mul_le _ _).trans ((degree _).1.trans (by omega))

omit [NeZero (2*m)] in
private theorem odd_hop (hc : Matched K) (a b : Fin 4) (h : sign a * sign b = -1)
    (t : Site m) (hn : K a b t ≠ 0) : dist t % 2 = 1 := by
  rw [dist_mod]
  by_contra e
  apply hn
  exact hc.support a b t (by rw [h]; norm_num [alt,show t.val%2 = 0 by omega])

private theorem odd_degree (hr : Local R K) (hc : Matched K)
    (a b : Fin 4) (h : sign a * sign b = -1) :
    oddPoly (K a b) = 0 ∨ 2*(oddPoly (K a b)).natDegree+1 ≤ R := by
  have radius (t : Site m) (he : K a b t ≠ 0) : 2*(dist t/2)+1 ≤ R := by
    have hd := odd_hop hc a b h t he
    have ht : ¬R < dist t := fun ht => he (hr a b _ (by rwa [← dist_eq]))
    omega
  by_cases hp : R = 0
  · left
    apply Finset.sum_eq_zero
    intro t _
    have hz : K a b t = 0 := by by_contra he; have := radius t he; omega
    simp [hz]
  right
  suffices (oddPoly (K a b)).natDegree ≤ (R-1)/2 by omega
  apply natDegree_sum_le_of_forall_le
  intro t _
  by_cases hn : K a b t = 0
  · simp [hn]
  exact (natDegree_C_mul_le _ _).trans ((degree _).2.trans (by have := radius t hn; omega))

private theorem even_symbol (hc : Matched K) (w : Waves m) (i : Site m) (hi : w.s i ≠ 0)
    (a b : Fin 4) (h : sign a * sign b = 1) :
    symbol K w i a b = (evenPoly (K a b)).eval (w.s i^2) := by
  simp only [symbol,Matrix.of_apply,evenPoly,eval_finsetSum,eval_mul,eval_C]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : dist t % 2 = 0
  · obtain ⟨f,g⟩ := even_value w i hi t ht
    unfold wave Waves.basis
    unfold sign at h
    split_ifs at h ⊢ <;> first | exact congrArg (K a b t * ·) f |
      exact congrArg (K a b t * ·) g | norm_num at h
  rw [dist_mod] at ht
  simp [hc.support a b t (by rw [h]; norm_num [alt,ht])]

private theorem odd_symbol (hc : Matched K) (w : Waves m) (i : Site m) (hi : w.s i ≠ 0)
    (a b : Fin 4) (ha : sign a = 1) (hb : sign b = -1) :
    symbol K w i a b = w.s i * (oddPoly (K a b)).eval (w.s i^2) := by
  have f : wave w i a = w.f i := by
    unfold wave Waves.basis
    unfold sign at ha
    split_ifs at ha ⊢ <;> first | rfl | norm_num at ha
  have g : wave w i b = w.g i := by
    unfold wave Waves.basis
    unfold sign at hb
    split_ifs at hb ⊢ <;> first | rfl | norm_num at hb
  simp only [symbol,Matrix.of_apply,oddPoly,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,f,g]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : K a b t = 0
  · simp [h]
  rw [odd_value w i hi t (odd_hop hc a b (by rw [ha,hb,one_mul]) t h)]
  ring

def Fits (m R : ℕ) : Prop := ∃ D : Design R, ∀ k, D.Passes (gap (m := m) k)

/-- One design represents the four retained entries on every live wave. -/
theorem design_of_kernel (w : Waves m) {A : Kernel m} (hr : Local R A) (hc : Matched A) :
    ∃ D : Design R, ∀ i, w.s i ≠ 0 →
      let y := w.s i^2
      let U := symbol A w i
      U 0 1 = w.s i*D.u.eval y ∧ U 0 2 = D.p.eval y ∧
      U 1 3 = D.w.eval y ∧ U 2 3 = w.s i*D.v.eval y := by
  let D : Design R :=
    ⟨oddPoly (A 0 1),evenPoly (A 0 2),evenPoly (A 1 3),oddPoly (A 2 3),
      odd_degree hr hc _ _ (by norm_num [sign,Fin.ext_iff]),even_degree hr _ _,
      even_degree hr _ _,odd_degree hr hc _ _ (by norm_num [sign,Fin.ext_iff])⟩
  refine ⟨D,fun i hi => ?_⟩
  exact ⟨odd_symbol hc w i hi 0 1 rfl rfl,
    even_symbol hc w i hi 0 2 (by norm_num [sign,Fin.ext_iff]),
    even_symbol hc w i hi 1 3 (by norm_num [sign,Fin.ext_iff]),
    odd_symbol hc w i hi 2 3 rfl rfl⟩

theorem fits_of_check (w : Waves m) (hm : 3 ≤ m) (h : Check w R) : Fits m R := by
  obtain ⟨A,hr,hc,hp⟩ := h
  obtain ⟨D,hD⟩ := design_of_kernel w hr hc
  refine ⟨D,?_⟩
  intro k
  obtain ⟨i,hi,he⟩ := sample_mode w hm k
  rw [← he,Design.Passes,test_iff]
  have g := hp i hi
  dsimp only at g
  obtain ⟨hu,hp,hw,hv⟩ := hD i hi
  rw [hu,hp,hw,hv] at g
  exact g

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
