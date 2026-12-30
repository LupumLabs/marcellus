import Max.Hypotheses.PolyMax.Challenge.Transverse.Anchors

/-! # Transverse samples on fixed distance intervals

The transverse test is R2.H2.R3.H2 of open-math-agents. The one-site
transfer in `Test.ratios` uses its exact minimality hypothesis. It
allows arbitrarily weak transverse poles and costs one budget per
labelled ratio interval. `Test.anchored` bounds the part where the
smaller radius is comparable to an intersite distance.

To include roots with *no* transverse old pole, `RadiusTest.intervals`
introduces a fresh pair. On the resulting n+2 sites the guaranteed
comparison is `Record.Minimal (n+1)`, one site short of the board test.
`Test 1` asks for the transverse bound with that relaxed comparison.
`Test 0` itself suffices if the intervening maximum grows by only one.

For this two-site reduction we give the precise additional scale
hypothesis and its polynomial cost below. Neither a polynomial scale
cover nor the bound with relaxed comparison is assumed unconditionally.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set

set_option autoImplicit false
noncomputable section

variable {n L C d A e : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {B : ℕ → ℕ}

/-- The board's transverse step, with the prescribed comparison against
every smaller size. -/
def H2 : Prop := ∃ C d : ℕ, Test 0 (fun n => C*n^d)

theorem keep_maximum {x : Fin (maxCount n) → Space} (inj : Function.Injective x)
    (roots : ∀ k, Nondegenerate p q (x k)) :
    (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard := by
  have sub : range x ⊆ nondegenerateEquilibria q p :=
    range_subset_iff.mpr fun k => mem_nondegenerate_iff.mpr (roots k)
  simpa using inj.encard_range.trans (encard_mono sub)

/-- Up to L different labelled intervals in total. The endpoints and
labels may be chosen after selecting the maximizing family. -/
def RadiusModel (n L : ℕ) : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (x : Fin (maxCount n) → Space),
    Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ Function.Injective x ∧
    (∀ k, Nondegenerate p q (x k)) ∧
    ∃ m ≤ L, ∃ (j : Fin m → Fin n) (R : Fin m → ℝ), (∀ a, 0 < R a) ∧
      ∀ k, ∃ a, Radius p q (x k) (j a) (R a)

theorem RadiusTest.model (test : RadiusTest n B) (hn : 2 ≤ n) (h : RadiusModel n L) :
    maxCount n ≤ 2 * L * B (n+2) := by
  obtain ⟨p,q,x,hp,hq,inj,roots,m,le,j,R,pos,cover⟩ := h
  have bound := test.intervals hn hp hq (keep_maximum inj roots) inj roots j R pos cover
  rw [Fintype.card_fin,Fintype.card_fin] at bound
  exact bound.trans (by gcongr)

/-- A fixed list of L scales for each maximal label suffices. -/
theorem RadiusTest.bins (test : RadiusTest n B) (hn : 2 ≤ n)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) {x : Fin (maxCount n) → Space}
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (R : Fin n → Fin L → ℝ) (pos : ∀ i a, 0 < R i a)
    (cover : ∀ k, ∃ i a, Radius p q (x k) i (R i a)) :
    maxCount n ≤ 2 * n * L * B (n+2) := by
  have h := test.intervals hn hp hq (keep_maximum inj roots) inj roots
    (fun u : Fin n × Fin L => u.1) (fun u => R u.1 u.2) (fun u => pos _ _)
    (fun k => by obtain ⟨i,a,h⟩ := cover k; exact ⟨(i,a),h⟩)
  simpa [mul_assoc] using h

/-- The cover condition always holds with as many labels as roots.
Whether a much smaller cover exists is left open. -/
theorem radiusModel_of_le (hn : 0 < n) (le : maxCount n ≤ L) : RadiusModel n L := by
  obtain ⟨cert,pass,gp,_⟩ := maxCount_certified 0 hn
  obtain ⟨x,inj,roots⟩ := pass.roots
  let p := sites cert
  let q := charges cert
  have peak (k) : ∃ j, ∀ i, mass p q (x k) i ≤ mass p q (x k) j := by
    obtain ⟨j,_,big⟩ := Finset.exists_max_image Finset.univ (mass p q (x k))
      ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    exact ⟨j,fun i => big i (Finset.mem_univ _)⟩
  choose j big using peak
  have pos (k) : 0 < ‖x k-p (j k)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ((roots k).1.1 _))
  exact ⟨p,q,x,gp.injective,gp.active,inj,roots,_,le,j,fun k => ‖x k-p (j k)‖,pos,
    fun k => ⟨k,big k,le_rfl,by linarith [pos k]⟩⟩

/-- The exponent adds the degree of the labelled interval count. -/
theorem power (test : Test 1 (fun n => C*n^d)) (cover : ∀ n, 2 ≤ n → RadiusModel n (A*n^e)) :
    Bound (fun n => (maxCount 1 + 2*A*C*2^d)*n^(e+d)) := by
  rw [bound_iff_maxCount]
  intro n hn
  by_cases lo : 2 ≤ n
  · have h := RadiusTest.model (Or.inl test) lo (cover n lo)
    calc
      _ ≤ 2 * (A*n^e) * (C*(n+2)^d) := h
      _ ≤ 2 * (A*n^e) * (C*(2*n)^d) := by gcongr; omega
      _ = 2*A*C*2^d*n^(e+d) := by rw [pow_add,mul_pow]; ring
      _ ≤ _ := by gcongr; omega
  · have : n = 1 := by omega
    subst n
    simp

/-- This equivalence separates the relaxed record comparison from the
possibility of arbitrarily many very different distance scales. -/
theorem polynomial_iff :
    PolynomialBound ↔ (∃ C d : ℕ, Test 1 (fun n => C*n^d)) ∧
      ∃ A e : ℕ, ∀ n, 2 ≤ n → RadiusModel n (A*n^e) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨⟨C,d,test_of_bound h⟩,C,d,fun n hn =>
      radiusModel_of_le (by omega) ((bound_iff_maxCount _).mp h n (by omega))⟩
  · rintro ⟨⟨_,_,h⟩,_,_,r⟩
    exact ⟨_,_,power h r⟩

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
