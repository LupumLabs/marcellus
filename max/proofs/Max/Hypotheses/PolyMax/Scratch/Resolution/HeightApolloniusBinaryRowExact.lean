import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowOpen
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryZone
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryNecessary

/-! # The exact bill for a signed word

The sign in a cleared equation can vary on every observation.
Retaining width r observations on the full-rank menu suffices to
kill both polynomials globally. That many are necessary even if
only their vanishing on the sample is requested.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowExact

open HeightApolloniusBinaryRowOpen HeightApolloniusBinaryRowRank HeightApolloniusBinarySigned
open HeightApolloniusRestriction HeightApolloniusBinaryStrong HeightApolloniusBinaryNecessary
open HeightApolloniusBinaryRepeat Finset Set
open HeightApolloniusJet (Poly)
open HeightApolloniusBinary (Bits support)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k r m : ℕ} {x : Fin (m+1) → Space} {T : Set Space} {Y : Finset Space}
  {p : Fin (count k 0 m) → Space} {w : Bits (count k 0 m)} {P Q : Poly}

theorem rigid (ok : All k r m p x) (sub : T ⊆ range x) (wc : w ∈ code k 0 m)
    (nz : w ≠ 0) (a : P.totalDegree ≤ r) (b : Q.totalDegree ≤ r)
    (many : (↑(width r - 1) : ℕ∞) <
      {y ∈ T | (read y P)^2 = (read y Q)^2 * product p (support w) y}.encard) :
    P = 0 ∧ Q = 0 := by
  let t := univ.filter fun i =>
    (read (x i) P)^2 = (read (x i) Q)^2 * product p (support w) (x i)
  have inc : {y ∈ T | (read y P)^2 = (read y Q)^2 * product p (support w) y} ⊆
      x '' (t : Set (Fin (m+1))) := by
    rintro y ⟨hy,e⟩
    obtain ⟨i,rfl⟩ := sub hy
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have lt := many.trans_le ((encard_mono inc).trans (encard_image_le ..))
  rw [encard_coe_eq_coe_finsetCard,Nat.cast_lt] at lt
  let A : Pair r := (⟨P,(MvPolynomial.mem_restrictTotalDegree ..).mpr a⟩,
    ⟨Q,(MvPolynomial.mem_restrictTotalDegree ..).mpr b⟩)
  have h (i) : ∃ s : Bool, i ∈ t → row r p w s (x i) A = 0 := by
    by_cases hit : i ∈ t
    · obtain ⟨s,z⟩ := signs (A := A) (p := p) (w := w) (x := x i) (mem_filter.mp hit).2
      exact ⟨s,fun _ => z⟩
    exact ⟨true,fun e => (hit e).elim⟩
  choose σ z using h
  have inj := ok (⟨w,wc⟩,σ,t) nz (by change width r ≤ t.card; omega)
  have ker : A ∈ LinearMap.ker (rows r p w σ t x) := HeightApolloniusBinaryRowRank.mem.mpr z
  rw [LinearMap.ker_eq_bot.mpr inj,Submodule.mem_bot] at ker
  exact ⟨congrArg (fun v : Pair r => v.1.val) ker,congrArg (fun v : Pair r => v.2.val) ker⟩

theorem strong (ok : All k r m p x) (sub : T ⊆ range x) {b : ℕ} (bill : width r ≤ b+1) :
    Strong p T r b (code k 0 m) := by
  intro w wc nz P Q a d many
  have low : (↑(width r - 1) : ℕ∞) ≤ b := Nat.cast_le.mpr (by omega)
  obtain ⟨l,h⟩ := rigid ok sub wc nz a d (low.trans_lt many)
  intro y _
  rw [l,h,map_zero]
  exact ⟨rfl,rfl⟩

theorem sharp (kp : 0 < k) (ok : All k r m p x) (sub : ↑Y ⊆ range x)
    (many : width r ≤ Y.card) :
    Rich r Y ∧ ∀ b, Strong p Y r b (code k 0 m) ↔ width r ≤ b+1 := by
  obtain ⟨w,wc,nz⟩ := HeightApolloniusBinaryZone.live kp m
  have low : (↑(width r - 1) : ℕ∞) < (Y : Set Space).encard := by
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_lt]
    have := positive r
    omega
  have rich : Rich r Y := by
    intro P a vanish
    refine (rigid ok sub wc nz a (Q := 0) (by simp) (low.trans_le (encard_mono ?_))).1
    intro y hy
    exact ⟨hy,by simp [vanish y hy]⟩
  refine ⟨rich,fun b => ⟨fun h => ?_,strong ok sub⟩⟩
  by_cases gt : b < Y.card
  · exact needed h wc nz rich gt
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowExact
