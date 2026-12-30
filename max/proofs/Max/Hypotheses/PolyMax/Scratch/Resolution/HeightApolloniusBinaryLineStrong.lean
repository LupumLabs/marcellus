import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRepeat
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLine

/-! # Exact rejection at any prescribed test degree on the line

A single test has at most 2(r+k(r+1)) successes on the axis for
any nonzero repeated word, unless both coefficients vanish on the
whole axis. Neither coefficient is assumed to be nonzero elsewhere.
This is uniform over arbitrary subsets, including infinite ones.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLineStrong

open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusBinaryLine
open HeightApolloniusBinaryStrong HeightApolloniusBinaryRepeat Polynomial Set
open HeightApolloniusBinary (Bits support)

set_option autoImplicit false
noncomputable section

variable {n r k m : ℕ} {S : Set Space} {a : Fin n → ℝ} {s : Finset (Fin n)}
  {P Q : Poly}

def test (a : Fin n → ℝ) (s : Finset (Fin n)) (P Q : Poly) :=
  (along P)^2 - (along Q)^2 * radial a s

theorem test_degree (a : Fin n → ℝ) (s : Finset (Fin n))
    (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r) :
    (test a s P Q).natDegree ≤ 2*(r+s.card) := by
  have hp := (degree P).trans hP
  have hq := (degree Q).trans hQ
  unfold test
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow]
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_pow,radial_degree]
    omega

theorem zero (heavy : r < s.card) (hP : P.totalDegree ≤ r) (eq : test a s P Q = 0) :
    along P = 0 ∧ along Q = 0 := by
  have id := sub_eq_zero.mp eq
  have hq : along Q = 0 := by
    by_contra nq
    have h := congrArg natDegree id
    rw [natDegree_mul (pow_ne_zero 2 nq) (radial_ne a s),natDegree_pow,radial_degree] at h
    have := (degree P).trans hP
    omega
  exact ⟨sq_eq_zero_iff.mp (by rw [id,hq,zero_pow (by decide : 2 ≠ 0),zero_mul]),hq⟩

theorem roots (axis : S ⊆ range line) (ne : test a s P Q ≠ 0) :
    {x ∈ S | (read x P)^2 = (read x Q)^2 * product (line ∘ a) s x}.encard ≤
      (test a s P Q).natDegree := by
  classical
  let f := test a s P Q
  have sub : {x ∈ S | (read x P)^2 = (read x Q)^2 * product (line ∘ a) s x} ⊆
      line '' (f.roots.toFinset : Set ℝ) := by
    rintro x ⟨hx,e⟩
    obtain ⟨t,rfl⟩ := axis hx
    refine ⟨t,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr ?_),rfl⟩
    change eval t (test a s P Q) = 0
    rw [test,eval_sub,eval_pow,eval_mul,eval_pow,value,value,radial_eval,e,sub_self]
  refine (encard_mono sub).trans ((encard_image_le ..).trans ?_)
  rw [encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr ((Multiset.toFinset_card_le _).trans (card_roots' _))

def cap (k r : ℕ) := 2*(r+k*(r+1))

theorem strong (a : Fin (count k r m) → ℝ) (axis : S ⊆ range line) :
    Strong (line ∘ a) S r (cap k r) (code k r m) := by
  intro w wc nz P Q hP hQ many
  have eq : test a (support w) P Q = 0 := by
    by_contra ne
    apply many.not_ge
    apply (roots axis ne).trans
    exact Nat.cast_le.mpr ((test_degree _ _ hP hQ).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (upper wc) _)))
  obtain ⟨p,q⟩ := zero (lower wc nz) hP eq
  intro x hx
  obtain ⟨t,rfl⟩ := axis hx
  rw [← value,← value,p,q,eval_zero]
  exact ⟨rfl,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLineStrong
