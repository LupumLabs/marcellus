import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentComparison

/-! # Four fixed lengths per ordered site pair for signed folds

The lengths are the distance to the last site of a prefix and the
three crossover radii for orders −4, −3, 0. They depend on the
array and the transport plan, never on the tested critical position.
Ties within a prefix, vanishing modes, repeated lengths and empty
lists of transfers all use the same price.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentLocate

open RayMomentActual RayMomentBase RayMomentInner RaySignedPlan RaySignedCloud
open RaySplit RayCrossover RayNormal RayLengths Finset

set_option autoImplicit false
noncomputable section

variable {n l k L b : ℕ} {p : Fin n → Space} {x c e : Space} {s : Finset (Fin n)}
  {q : Fin n → ℝ} {a : Plan n l} {C ε r A B E : ℝ}

theorem compare (kp : 1 ≤ k) (rp : 0 < r) (ap : 0 ≤ A) (bp : 0 ≤ B)
    (h : tail r (cut k A B) ≤ ε) :
    min (A / r^k) B ≤ ε * max (A / r^k) B := by
  refine RayCrossover.compare kp rp (by positivity) bp (cut_nonneg k ap bp) ?_ h
  intro nz
  rw [power kp ap (bp.lt_of_ne nz.symm)]
  field_simp

theorem neighboring (rp : 0 < r) (ap : 0 ≤ A) (bp : 0 ≤ B)
    (h : tail r (cut 1 B A) ≤ ε) :
    min (A / r^3) (B / r^4) ≤ ε * max (A / r^3) (B / r^4) := by
  rw [min_comm,max_comm]
  refine RayCrossover.compare (le_refl 1) rp (by positivity) (by positivity)
    (cut_nonneg _ bp ap) ?_ h
  intro nz
  have pos := ap.lt_of_ne (by intro z; simp [← z] at nz)
  rw [power (le_refl 1) bp pos]
  field_simp

theorem pay (b : Constants C) (h : Quiet p x c s ε) (ax : Axis p (add q a) x e)
    (a₁ : tail (dist x c) (cut 1 (carry p a s) (load q s)) ≤ ε)
    (a₂ : tail (dist x c) (cut 3 (load q s) (exterior p q a c s)) ≤ ε)
    (a₃ : tail (dist x c) (cut 4 (carry p a s) (exterior p q a c s)) ≤ ε) :
    dist x c * RayFoldSignal.cubic p (add q a) x e ≤
      4096*C^2*(ε * RayMomentBase.gauge p q a x c s) := by
  have rp := h.1.pos
  have aa := load_nonneg q s
  have bb := carry_nonneg p a s
  have cc := outer_nn p q a c s
  have ma : 0 ≤ load q s / dist x c^3 := by positivity
  have mb : 0 ≤ carry p a s / dist x c^4 := by positivity
  have left : load q s / dist x c^3 ≤ RayMomentBase.gauge p q a x c s :=
    (le_add_of_nonneg_right mb).trans (le_add_of_nonneg_right cc)
  have right : carry p a s / dist x c^4 ≤ RayMomentBase.gauge p q a x c s :=
    (le_add_of_nonneg_left ma).trans (le_add_of_nonneg_right cc)
  have far : exterior p q a c s ≤ RayMomentBase.gauge p q a x c s :=
    le_add_of_nonneg_left (add_nonneg ma mb)
  apply RayMomentScalar.small (RayMomentComparison.components b h ax) b.first.one h.2.1 ma mb cc
  · exact (neighboring rp aa bb a₁).trans (mul_le_mul_of_nonneg_left (max_le left right) h.2.1)
  · exact (compare (by decide) rp aa cc a₂).trans
      (mul_le_mul_of_nonneg_left (max_le left far) h.2.1)
  exact (compare (by decide) rp bb cc a₃).trans
    (mul_le_mul_of_nonneg_left (max_le right far) h.2.1)

def slots (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (i : Fin n) (u : Index n) :=
  let s := group p i u.1
  let A := load q s
  let B := carry p a s
  let E := exterior p q a (p i) s
  ![dist (p i) (p u.1),cut 1 B A,cut 3 A E,cut 4 B E] u.2

theorem slot_nn (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l)
    (i : Fin n) (u : Index n) : 0 ≤ slots p q a i u := by
  rcases u with ⟨j,t⟩
  have ca := load_nonneg q (group p i j)
  have cb := carry_nonneg p a (group p i j)
  have ce := outer_nn p q a (p i) (group p i j)
  fin_cases t
  · exact dist_nonneg
  · exact cut_nonneg 1 cb ca
  · exact cut_nonneg 3 ca ce
  exact cut_nonneg 4 cb ce

theorem locate (h : Constants C) (big : 4096*C^2 ≤ 2^b) {i j : Fin n}
    (layout : Layout p x (p i) (group p i j)) (ax : Axis p (add q a) x e)
    (positive : 0 < RayFoldSignal.cubic p (add q a) x e)
    (rise : RayMomentBase.gauge p q a x (p i) (group p i j) ≤
      2^L * (dist x (p i) * RayFoldSignal.cubic p (add q a) x e)) :
    ∃ u, 1 ≤ 2^(L+b) * tail (dist x (p i)) (slots p q a i u) := by
  let v (u : Index n) := tail (dist x (p i)) (slots p q a i u)
  obtain ⟨u,_,largest⟩ := exists_max_image univ v ⟨(i,0),mem_univ _⟩
  have ep : 0 ≤ v u := RayCrossover.nonneg layout.pos.le (slot_nn ..)
  have up : 4096*C^2 ≤ 2^(L+b) :=
    big.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  refine ⟨u,?_⟩
  by_cases quiet : 32*v u ≤ 1
  · have qh : Quiet p x (p i) (group p i j) (v u) :=
      ⟨layout,ep,quiet,fun k => largest (k,0) (mem_univ _)⟩
    have test := pay h qh ax (largest (j,1) (mem_univ _))
      (largest (j,2) (mem_univ _)) (largest (j,3) (mem_univ _))
    apply le_of_mul_le_mul_right _ (mul_pos layout.pos positive)
    rw [one_mul,pow_add]
    exact test.trans ((mul_le_mul big (mul_le_mul_of_nonneg_left rise ep)
      (mul_nonneg ep (gauge_nn ..)) (by positivity)).trans_eq (by unfold v; ring))
  have cp := h.first.one
  have lo : 32 ≤ (2:ℝ)^(L+b) := by nlinarith only [cp,up]
  exact (not_le.mp quiet).le.trans (mul_le_mul_of_nonneg_right lo ep)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentLocate
