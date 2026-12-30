import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBasis
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayRate

/-! # Low-degree square-class independence for mixed physical samples

The sample may contain ordinary moving-strength events, regular starts
and arrivals on finitely many transverse bias directions. A different
set of up to K missed positions is allowed for every putative law.
One pays nK before comparing the population to the width of the
binary quotient. Neither supplied frames nor separation hypotheses
are inputs to the rank estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusQuotient

open HeightApolloniusRayMix HeightApolloniusOrientation HeightApolloniusBasis
open HeightApolloniusRate HeightApolloniusRelax SignSpread SignSpread.Rates
open Filter Set

set_option autoImplicit false
noncomputable section

variable {n d e m K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {J : Finset (Option Space)} {S : Set Space}

def Seen (p : Fin n → Space) (q : Fin n → ℝ) (J : Finset (Option Space)) (S : Set Space) :=
  ∀ x ∈ S, ∃ a ∈ J, lane p q a x

theorem away (ev : Seen p q J S) : ∀ x ∈ S, ∀ i, x ≠ p i := by
  intro x hx
  obtain ⟨a,_,hit⟩ := ev x hx
  cases a with
  | none =>
    rcases hit with reg | ⟨_,_,_,crit,_⟩
    · exact reg.1.1
    simpa only [Prepared.line,SignSpread.Generic.sites] using crit.root.1
  | some _ => exact hit.2.1.1.1.1

theorem sample (ev : Seen p q J S) (d : ℕ)
    (big : (↑(e+n*K) : ℕ∞) < S.encard) :
    ∃ T : Finset Space, (T : Set Space) ⊆ S ∧ e < T.card ∧ Covers p q J T ∧
      ∃ F : Frame n (rank p S d K) (degree n d), HeightApolloniusDemandBits.Valid F p T := by
  obtain ⟨_,F,V,_,_,_,sub,small,ok⟩ := build (away ev) d K
  have high : (e : ℕ∞) < V.encard := by
    by_contra! le
    have inc : S ⊆ V ∪ (S \ V) := fun _ h => or_iff_not_imp_left.mpr fun f => ⟨h,f⟩
    rw [Nat.cast_add] at big
    exact big.not_ge ((encard_mono inc).trans ((encard_union_le ..).trans (add_le_add le small)))
  have step := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr high
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at step
  obtain ⟨U,inside,len⟩ := Set.exists_subset_encard_eq step
  have fin := Set.finite_of_encard_eq_coe len
  have useV (x) (hx : x ∈ fin.toFinset) := inside (fin.mem_toFinset.mp hx)
  rw [fin.encard_eq_coe_toFinset_card] at len
  refine ⟨fin.toFinset,fun x hx => sub (useV x hx),?_,fun x hx => ev x (sub (useV x hx)),
    F,fun x hx => (ok _ (useV x hx)).2,Or.inr fun x hx => (ok _ (useV x hx)).1⟩
  exact Nat.lt_of_succ_le (Nat.cast_injective (R := ℕ∞) len).symm.le

theorem increase {r s : ℕ} (le : r ≤ s) : degree n r ≤ degree n s :=
  Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.add_le_add_right le _)) _

theorem slow_degree {D : ℕ → ℕ} (sub : Slow D) : Slow (fun n => degree n (D n)) := by
  intro d hd
  filter_upwards [sub (2*d) (by omega),Rate.poly 5 (2*d) 2 (by omega),
    eventually_ge_atTop 1] with n test low one
  have wide : n ≤ n^2 := by simpa using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have first := Nat.mul_le_mul_right (D n) wide
  have second := Nat.le_mul_of_pos_right (n^2) (Nat.le_max_left 1 (D n))
  have third := Nat.mul_le_mul_left (n^2) (Nat.le_max_right 1 (D n))
  calc
    degree n (D n) ≤ 5*n^2 * max 1 (D n) := by
      rw [HeightApolloniusBasis.degree,mul_add,mul_left_comm n 2 n,← sq,mul_assoc]
      omega
    _ ≤ 2^(n/(2*d)) * 2^(n/(2*d)) := Nat.mul_le_mul low (max_le Nat.one_le_two_pow test)
    _ ≤ 2^(n/d) := by
      rw [← pow_add,mul_comm 2 d,← Nat.div_div_eq_div_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem demand {D : ℕ → ℕ} (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) J S, Seen p q J S →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → ∀ r ≤ D n, ∀ K : ℕ,
      (↑(J.card * 2^u + n*K) : ℕ∞) < S.encard → (m-1)*u < m*rank p S r K := by
  filter_upwards [HeightApolloniusRayRate.all (slow_degree sub) hd hm] with n pay
  intro p q J S ev u low high r hr K big
  obtain ⟨T,_,many,cover,F,ok⟩ := sample ev r big
  exact pay p q J T cover u low high many _ (increase hr) _ F ok

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusQuotient
