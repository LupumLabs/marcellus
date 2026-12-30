import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentModes

/-! # Only comparable orders can support the radial cubic

The three upper envelopes A, B, E stand for interior monopoles,
interior transfers and all exterior terms. If every pair is
unbalanced by ε, at most one envelope exceeds ε times the total.
The null residual suppresses its contribution even at the dipole
equator. No strict ordering of equal or zero envelopes is imposed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentScalar

set_option autoImplicit false
noncomputable section

variable {A B E C M N U V W S ε : ℝ}

structure Data (A B E C ε W : ℝ) : Prop where
  bound : ∃ M N U V : ℝ,
    W ≤ V + M + N ∧
    M ≤ C * A ∧ N ≤ C * B ∧
    M ≤ C * (U + C * B) ∧ N ≤ 66 * (U + C * A) ∧
    U ≤ 16*C*ε*A + 4*C*ε*B + 16*C*E ∧
    V ≤ 16*C*ε*A + 4*C*ε*B + 32*C*ε*E

theorem exposed (one : 1 ≤ C) (sp : 0 ≤ S)
    (pay : W ≤ V + M + N) (v : V ≤ 32*C*S) (m : M ≤ 34*C^2*S)
    (n : N ≤ 2178*C*S) : W ≤ 4096*C^2*S := by
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one
    (show 1 ≤ 2 by decide)) sp
  rw [pow_one] at hi
  linarith only [pay,v,m,n,hi,mul_nonneg (sq_nonneg C) sp]

theorem basic (one : 1 ≤ C) (ep : 0 ≤ ε) (a : 0 ≤ A) (b : 0 ≤ B) (_e : 0 ≤ E)
    (v : V ≤ 16*C*ε*A + 4*C*ε*B + 32*C*ε*E) :
    V ≤ 32*C*(ε*(A+B+E)) := by
  have cp := zero_le_one.trans one
  linarith only [v,mul_nonneg (mul_nonneg cp ep) a,mul_nonneg (mul_nonneg cp ep) b]

theorem small (h : Data A B E C ε W) (one : 1 ≤ C) (ep : 0 ≤ ε)
    (a : 0 ≤ A) (b : 0 ≤ B) (e : 0 ≤ E)
    (ab : min A B ≤ ε * (A+B+E)) (ae : min A E ≤ ε * (A+B+E))
    (be : min B E ≤ ε * (A+B+E)) :
    W ≤ 4096*C^2*(ε*(A+B+E)) := by
  obtain ⟨⟨M,N,U,V,pay,cm,cn,dm,dn,hU,hV⟩⟩ := h
  let S := ε*(A+B+E)
  have sp : 0 ≤ S := by unfold S; positivity
  have cp := zero_le_one.trans one
  have v := basic one ep a b e hV
  have lo : C*S ≤ C^2*S := by
    simpa only [pow_one] using mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one (show 1 ≤ 2 by decide)) sp
  have lowA (l : A ≤ S) : M ≤ 34*C^2*S := by
    linarith only [cm,mul_le_mul_of_nonneg_left l cp,lo,mul_nonneg cp sp]
  have lowB (l : B ≤ S) : N ≤ 2178*C*S := by
    linarith only [cn,mul_le_mul_of_nonneg_left l cp,mul_nonneg cp sp]
  have lowE (l : E ≤ S) : U ≤ 32*C*S := by
    unfold S at *
    linarith only [hU,mul_le_mul_of_nonneg_left l cp,mul_nonneg (mul_nonneg cp ep) b,
      mul_nonneg (mul_nonneg cp ep) e]
  apply exposed one sp pay v
  · rcases min_le_iff.mp ab with u|u
    · exact lowA u
    rcases min_le_iff.mp ae with v|v
    · exact lowA v
    linarith only [dm,mul_le_mul_of_nonneg_left (lowE v) cp,
      mul_le_mul_of_nonneg_left u (sq_nonneg C),mul_nonneg (sq_nonneg C) sp]
  rcases min_le_iff.mp ab with u|u
  · rcases min_le_iff.mp be with v|v
    · exact lowB v
    linarith only [dn,lowE v,mul_le_mul_of_nonneg_left u cp]
  exact lowB u

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentScalar
