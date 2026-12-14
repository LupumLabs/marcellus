import Max.Arithmetic.DyadicStability
import Max.Arithmetic.DyadicResidueRefinement

/-! The extracted projection checker controls every complete nine- or eighteen-row grid. -/

namespace Max.Arithmetic.DyadicThresholdRefinement

open Aeneas Aeneas.Std Result MaxArithClosureSource
open DyadicResidueRefinement DyadicThreshold InterpolationJetRank

set_option autoImplicit false

/-- Row permutations are arbitrary. Even repeated points and negative projected
abscissae are covered by the returned depth. -/
theorem verify_dyadic_threshold_sound {p : dyadic.DyadicProjection} {family : dyadic.DyadicRows}
    {out : dyadic.VerifiedDyadicThreshold}
    (h : dyadic.verify_dyadic_threshold p family = ok (CertVerdict.Accept out)) :
    out.projection = p ∧ out.rows = family ∧ 3 ≤ p.s.val ∧ p.s.val ≤ 128 ∧
    match family with
    | .Nine => out.determinant_depth = ok 45#u32 ∧
      ∀ rows : Fin 9 → Row 2 3, Function.Bijective rows → ∀ i j z,
        (2 : ℤ) ^ 45 ∣ grid p.a.val p.b.val p.c.val p.r.val p.k.val rows i j z
    | .Eighteen => out.determinant_depth = ok 127#u32 ∧
      ∀ rows : Fin 18 → Row 3 3, Function.Bijective rows → ∀ i j z,
        (2 : ℤ) ^ 127 ∣ grid p.a.val p.b.val p.c.val p.r.val p.k.val rows i j z := by
  rw [threshold_spec] at h
  split_ifs at h with hs hover hv <;> cases h
  have hm : 8 ∣ 2 ^ p.s.val := pow_dvd_pow 2 (show 3 ≤ p.s.val by omega)
  have ha := hv.1.of_dvd hm
  have hb := hv.2.1.of_dvd hm
  refine ⟨rfl, rfl, by omega, by omega, ?_⟩
  cases family with
  | Nine =>
    refine ⟨rfl, fun rows hr => grid_dvd (V := 11) (by decide) ha hb hv.2.2 rows ?_⟩
    exact fun _ hu => DyadicTransport.nine ha hb hu rows hr
  | Eighteen =>
    refine ⟨rfl, fun rows hr => grid_dvd (V := 15) (by decide) ha hb hv.2.2 rows ?_⟩
    exact fun _ hu => DyadicTransport.eighteen ha hb hu rows hr

/-- Extra determinant depth for marked columns close to earlier columns. -/
def ClusterBound (p : dyadic.DyadicProjection) (n K b T : ℕ) : Prop :=
  ∀ rows : Fin n → Row K 3, Function.Bijective rows → ∀ i j z s bits,
    DyadicStability.Cluster b s bits i j z →
    (2 : ℤ) ^ (T + ∑ t ∈ s, (bits t + 1)) ∣
      grid p.a.val p.b.val p.c.val p.r.val p.k.val rows i j z

private lemma odd_bases {p : dyadic.DyadicProjection} {d : ℕ}
    (hs : 3 ≤ p.s.val) (hd : 1 ≤ d) (hv : ValidAt p d) :
    Odd p.a.val ∧ Odd p.b.val ∧ Odd p.c.val := by
  have hm : 2 ∣ 2 ^ p.s.val := pow_dvd_pow 2 (show 1 ≤ p.s.val by omega)
  have ha := hv.1.of_dvd hm
  have hb := hv.2.1.of_dvd hm
  have hc : p.c.val ≡ 1 [MOD 2] := calc
    _ ≡ 1 ^ p.r.val * p.c.val [MOD 2] := by rw [one_pow, one_mul]
    _ ≡ p.a.val ^ p.r.val * p.c.val [MOD 2] := (ha.symm.pow _).mul_right _
    _ ≡ p.b.val ^ p.k.val [MOD 2] := hv.2.2.of_dvd (pow_dvd_pow 2 hd)
    _ ≡ 1 [MOD 2] := by simpa only [one_pow] using hb.pow p.k.val
  exact ⟨Nat.odd_iff.mpr ha, Nat.odd_iff.mpr hb, Nat.odd_iff.mpr hc⟩

/-- The Rust check is independent of the chosen grid. At nine rows every marked
column matching an earlier one modulo eight gains a bit, at eighteen modulo sixteen.
Each further matching bit in all three coordinates adds another. -/
theorem verify_dyadic_threshold_cluster {p : dyadic.DyadicProjection}
    {family : dyadic.DyadicRows} {out : dyadic.VerifiedDyadicThreshold}
    (h : dyadic.verify_dyadic_threshold p family = ok (CertVerdict.Accept out)) :
    match family with
    | .Nine => ClusterBound p 9 2 3 45
    | .Eighteen => ClusterBound p 18 3 4 127 := by
  obtain ⟨_, _, hs, _, bound⟩ := verify_dyadic_threshold_sound h
  rw [threshold_spec] at h
  split_ifs at h with _ _ hv <;> cases h
  obtain ⟨ha, hb, hc⟩ := odd_bases hs (by cases family <;> decide) hv
  cases family <;> intro rows hr i j z s bits hcluster <;>
    exact DyadicStability.cluster_dvd ha hb hc (by decide) (by decide) (by decide)
      _ _ rows (bound.2 rows hr) hcluster

end Max.Arithmetic.DyadicThresholdRefinement
