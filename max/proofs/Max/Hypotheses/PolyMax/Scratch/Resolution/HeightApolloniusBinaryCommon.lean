import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryStrong

/-! # Exponentially sparse successes on one code across all samples

Let e be the reversal depth. For as many as 2^⌊e/8⌋ samples of more
than 2^(e−2) physical positions each, retain more than 2^(⌊3e/4⌋+2)
original observations per sample and one codelength-n binary space
of dimension ⌊e/2⌋. At every index every nonzero word has exact
square-law success fraction below 2^(−⌊e/8⌋−1), unless both test
polynomials vanish on the retained population. Polynomial pairs
may depend on the index, retained population and word.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCommon

open HeightApolloniusBinaryCode HeightApolloniusBinarySparse HeightApolloniusBinarySlice
open HeightApolloniusRate HeightApolloniusBinaryStrong HeightApolloniusRayMix
open HeightApolloniusBinaryShared SignSpread.Rates Set Filter
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d e r : ℕ} {D : ℕ → ℕ}

def Family {ι : Type*} (J : Finset ι) (p : ι → Fin n → Space) (S : ι → Set Space)
    (r e : ℕ) :=
  ∃ (T : ι → Set Space) (b : ι → ℕ) (C : Code n), dim C = e/2 ∧
    ∀ j ∈ J, Pick n r e (S j) (T j) (b j) ∧ Strong (p j) (T j) r (b j) C

theorem many (sub : Slow D) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (J : Finset ι) (p : ι → Fin n → Space)
      (q : ι → Fin n → ℝ) (a : ι → Option Space) (S : ι → Set Space),
      J.Nonempty → J.card ≤ 2^HeightApolloniusBinarySlice.width (depth n d) →
      (∀ j ∈ J, ∀ x ∈ S j, lane (p j) (q j) (a j) x) →
      (∀ j ∈ J, (↑(2^(depth n d-2) : ℕ) : ℕ∞) < (S j).encard) →
      Family J p S (D n) (depth n d) := by
  filter_upwards [inputs sub hd,joint sub hd (show 0 < 8 by decide)] with n window get
  intro ι J p q a S nz few hit high
  obtain ⟨he,hn,hr⟩ := window
  have all (j) (hj : j ∈ J) :=
    HeightApolloniusBinarySlice.take he hn hr (hit j hj) (high j hj)
  choose! T b keep using all
  have low : n ≤ 2^(HeightApolloniusBinarySlice.width (depth n d)) :=
    hn.trans (Nat.pow_le_pow_right (by decide) (by unfold HeightApolloniusBinarySlice.width; omega))
  obtain ⟨C,size,ok⟩ := get J p q (fun j => {a j}) T b nz
    (fun j hj x hx => ⟨_,Finset.mem_singleton_self _,hit j hj x ((keep j hj).sub hx)⟩)
    (gain (depth n d)) (by unfold gain; omega) (by unfold gain; omega)
    (fun j hj => by simpa using enough (keep j hj) low)
    (depth n d/2) _ few (by unfold gain HeightApolloniusBinarySlice.width; omega)
  exact ⟨T,b,C,size,fun j hj => ⟨keep j hj,upgrade (keep j hj).sparse (ok j hj)⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCommon
