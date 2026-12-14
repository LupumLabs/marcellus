import Max.Whitney.EllipsoidCurlVerifiedChecks
import Max.Whitney.WhitneyTetrahedralMoments

/-! The captured Whitney scalar operations are tied to the determinant formulas
used in the physical overlap proof. -/

namespace Max.WhitneyPatchWordReplay

open Aeneas Aeneas.Std Result
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open EllipsoidCurlVerifiedChecks (Exact)
open AffineTetrahedralOverlap WhitneyTetrahedralMoments
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open MaxEllipsoidCurlSource.patch_curl.geometry.kernel (whitney_component curl_component)

set_option autoImplicit false

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

theorem whitney_component_sound {la lb ga gb out : Rational}
    (run : whitney_component la lb ga gb = ok (some out)) :
    Valid out ∧ value out = value la * value gb - value lb * value ga := by
  unfold whitney_component at run
  obtain ⟨_ | forward, hf, run⟩ := bind_success run
  · cases run
  obtain ⟨_ | backward, hb, run⟩ := bind_success run
  · cases run
  obtain ⟨vf, ef⟩ := mul_sound hf
  obtain ⟨vb, eb⟩ := mul_sound hb
  simpa only [ef, eb] using sub_sound vf vb run

theorem curl_component_sound {a b c d out : Rational}
    (run : curl_component a b c d = ok (some out)) :
    Valid out ∧ value out = 2 * (value a * value b - value c * value d) := by
  unfold curl_component at run
  obtain ⟨_ | forward, hf, run⟩ := bind_success run
  · cases run
  obtain ⟨_ | backward, hb, run⟩ := bind_success run
  · cases run
  obtain ⟨_ | diff, hd, run⟩ := bind_success run
  · cases run
  obtain ⟨two, ht, run⟩ := bind_success run
  obtain ⟨vf, ef⟩ := mul_sound hf
  obtain ⟨vb, eb⟩ := mul_sound hb
  obtain ⟨_, ed⟩ := sub_sound vf vb hd
  have et : value two = 2 := by
    simpa using (Exact.from_word_sound (by decide : 0 < (1#u64 : U64).val) ht).2
  obtain ⟨vo, eo⟩ := mul_sound run
  exact ⟨vo, by rw [eo, et, ed, ef, eb, mul_comm]⟩

/-- A checked native sample has the rational value of the directed physical
edge basis at the specified overlap vertex. -/
theorem sampled_edge_sound (t : Tet) (a b : Fin 4) (q : VecQ) (k : Fin 3)
    (la : Exact (signedDetQ (Function.update t.vertex a q) / signedDetQ t.vertex))
    (lb : Exact (signedDetQ (Function.update t.vertex b q) / signedDetQ t.vertex))
    (ga : Exact (gradientNumeratorQ t a k / signedDetQ t.vertex))
    (gb : Exact (gradientNumeratorQ t b k / signedDetQ t.vertex)) {out : Rational}
    (run : whitney_component la.word lb.word ga.word gb.word = ok (some out)) :
    value out = whitneyQ t a b q k := by
  simpa only [la.exact, lb.exact, ga.exact, gb.exact, whitneyQ_from_determinants]
    using (whitney_component_sound run).2

end Max.WhitneyPatchWordReplay

/-- info: 'Max.WhitneyPatchWordReplay.sampled_edge_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchWordReplay.sampled_edge_sound

/-- info: 'Max.WhitneyPatchWordReplay.curl_component_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchWordReplay.curl_component_sound
