import Max.Hypotheses.PolyMax.Challenge.Gaps.Classes
import Max.Hypotheses.PolyMax.Challenge.Transverse

/-! # Compressing the three classes into labelled intervals

For each class start at the minimum radius actually observed and
increase the scale by factors of eight. Three classes together cost
at most L + floor(log₂ n) + 9 intervals per ordered pair.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gaps

open Electrostatics Record Transverse Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {J : Type} [Fintype J] {x : J → Space}

private theorem step {w : ℕ} (pw : 0 < w) {a t : ℝ} (pos : 0 < a)
    (lo : a ≤ t) (hi : t ≤ a*8^w) :
    ∃ k : Fin w, a*8^k.val ≤ t ∧ t ≤ 8*(a*8^k.val) := by
  induction w generalizing a with
  | zero => omega
  | succ w ih =>
    by_cases small : t ≤ a*8
    · exact ⟨⟨0,by omega⟩,by simpa using lo,by simpa [mul_comm] using small⟩
    have pw' : 0 < w := by
      by_contra! h
      have : w = 0 := by omega
      subst w
      simp at hi
      exact small hi
    obtain ⟨k,l,u⟩ := ih pw' (mul_pos pos (by norm_num : (0:ℝ) < 8))
      (le_of_not_ge small) (by rw [pow_succ] at hi; convert hi using 1; ring)
    refine ⟨k.succ,?_⟩
    rw [Fin.val_succ,pow_succ,show a*(8^k.val*8) = a*8*8^k.val by ring]
    exact ⟨l,u⟩

def windows (n L : ℕ) := (bits n L + 4) / 3

private theorem cover_size (n L : ℕ) :
    4 * factor n L ≤ (8 : ℝ)^windows n L := by
  rw [factor,show (4:ℝ) = 2^2 by norm_num,← pow_add,
    show (8:ℝ) = 2^3 by norm_num,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold windows
  omega

private theorem compress {K : Type} (t : J → ℝ) (tag : J → K) (pos : ∀ a, 0 < t a)
    (le : ∀ a b, tag a = tag b → t a ≤ 4 * factor n L * t b) :
    ∃ R : K × Fin (windows n L) → ℝ, (∀ z, 0 < R z) ∧
      ∀ a, ∃ d, R (tag a,d) ≤ t a ∧ t a ≤ 8 * R (tag a,d) := by
  classical
  have start (k : K) : ∃ r : ℝ, 0 < r ∧ ∀ a, tag a = k → r ≤ t a ∧ t a ≤ r*8^(windows n L) := by
    let s := univ.filter fun a => tag a = k
    by_cases nonempty : s.Nonempty
    · obtain ⟨b,hb,min⟩ := exists_min_image s t nonempty
      refine ⟨t b,pos b,fun a ha => ⟨min a (mem_filter.mpr ⟨mem_univ _,ha⟩),?_⟩⟩
      rw [mul_comm]
      exact (le a b (ha.trans (mem_filter.mp hb).2.symm)).trans
        (mul_le_mul_of_nonneg_right (cover_size n L) (pos b).le)
    · exact ⟨1,one_pos,fun a ha => (nonempty ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩).elim⟩
  choose r hr h using start
  have w : 0 < windows n L := by unfold windows bits; omega
  refine ⟨fun z => r z.1 * 8^z.2.val,fun z => mul_pos (hr _) (by positivity),fun a => ?_⟩
  exact step w (hr _) (h (tag a) a rfl).1 (h (tag a) a rfl).2

def cost (n L : ℕ) := n^2 * (L + Nat.log 2 n + 9)

private theorem size (n L : ℕ) :
    Fintype.card ((Fin n × Fin n × Kind) × Fin (windows n L)) ≤ cost n L := by
  have h : Fintype.card Kind = 3 := by decide
  simp only [Fintype.card_prod,Fintype.card_fin,h,cost]
  rw [show n*(n*3)*windows n L = n^2 * (3*windows n L) by ring]
  apply Nat.mul_le_mul_left
  unfold windows bits
  omega

/-- A cover for an arbitrary finite family, with no separation or
regularity hypothesis on its members. -/
theorem cover (hq : ∀ i, q i ≠ 0) (roots : ∀ a, Equilibrium p q (x a))
    (peaks : ∀ a, ∃ j, Peak L p q (x a) j) :
    ∃ m ≤ cost n L, ∃ (j : Fin m → Fin n) (R : Fin m → ℝ), (∀ b, 0 < R b) ∧
      ∀ a, ∃ b, Radius p q (x a) (j b) (R b) := by
  choose j pk using peaks
  choose i k fits using fun a => classify (hq _) (roots a) (pk a)
  let tag (a) := (j a,i a,k a)
  let t (a) := ‖x a-p (j a)‖
  have pos (a) : 0 < t a := norm_pos_iff.mpr (sub_ne_zero.mpr ((roots a).1 _))
  have le (a b) (eq : tag a = tag b) : t a ≤ 4 * factor n L * t b := by
    simp only [tag, Prod.mk.injEq] at eq
    have ha := fits a
    rw [eq.1,eq.2.1,eq.2.2] at ha
    unfold t
    rw [eq.1]
    exact ha.compare (fits b) (hq _) (roots a).1 (roots b).1
  obtain ⟨R,hr,h⟩ := compress t tag pos le
  let e := Fintype.equivFin ((Fin n × Fin n × Kind) × Fin (windows n L))
  refine ⟨_,size n L,fun z => (e.symm z).1.1,fun z => R (e.symm z),fun z => hr _,fun a => ?_⟩
  obtain ⟨d,hd⟩ := h a
  refine ⟨e (tag a,d),?_⟩
  simp only [e.symm_apply_apply]
  exact ⟨(pk a).big,hd⟩

theorem model (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {y : Fin (maxCount n) → Space} (inj : Function.Injective y)
    (roots : ∀ a, Nondegenerate p q (y a)) (peaks : ∀ a, ∃ j, Peak L p q (y a) j) :
    RadiusModel n (cost n L) := by
  exact ⟨p,q,y,hp,hq,inj,roots,cover hq (fun a => (roots a).1) peaks⟩

/-- Only the marked roots need satisfy the relative net comparison. -/
theorem count {B : ℕ → ℕ} (test : RadiusTest n B) (hn : 2 ≤ n)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (keep : (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard)
    (inj : Function.Injective x) (roots : ∀ a, Nondegenerate p q (x a))
    (peaks : ∀ a, ∃ j, Peak L p q (x a) j) :
    Fintype.card J ≤ 2 * cost n L * B (n+2) := by
  obtain ⟨m,le,j,R,pos,h⟩ := cover hq (fun a => (roots a).1) peaks
  have bound := test.intervals hn hp hq keep inj roots j R pos h
  rw [Fintype.card_fin] at bound
  exact bound.trans (by gcongr)

end
end Max.Hypotheses.PolyMax.Challenge.Gaps
