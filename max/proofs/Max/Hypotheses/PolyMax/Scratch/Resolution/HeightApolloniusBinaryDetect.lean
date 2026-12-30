import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCloud
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryStrong
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRepeat

/-! # Exact global coefficient detection by a finite cloud

An open full-rank test at degree 2(r+k) handles every nonempty
support of size at most k for any injective array. If both sides
vanish on many rows then both polynomials are identically zero,
including away from the sample. No denominator guard is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryDetect

open HeightApolloniusDimension HeightApolloniusBinaryRankDrop HeightApolloniusBinaryCloud
open HeightApolloniusRestriction HeightApolloniusBinaryStrong
open HeightApolloniusJet (Poly)
open HeightApolloniusBinaryRepeat HeightApolloniusRatio Module Finset Set
open HeightApolloniusBinary (Bits support)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k r D n m : ℕ} {x : Fin m → Space} {T : Set Space}
  {p : Fin n → Space} {s : Finset (Fin n)} {P Q : Poly}

theorem detect (ok : Ready D x) (sub : T ⊆ range x) (deg : P.totalDegree ≤ D)
    (many : (bill D : ℕ∞) < {y ∈ T | read y P = 0}.encard) : P = 0 := by
  let t := univ.filter fun i => read (x i) P = 0
  have inc : {y ∈ T | read y P = 0} ⊆ x '' (t : Set (Fin m)) := by
    rintro y ⟨hy,e⟩
    obtain ⟨i,rfl⟩ := sub hy
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have lt := many.trans_le ((encard_mono inc).trans (encard_image_le ..))
  rw [encard_coe_eq_coe_finsetCard,Nat.cast_lt,bill] at lt
  let A : Low D := ⟨P,(MvPolynomial.mem_restrictTotalDegree ..).mpr deg⟩
  have zero : A ∈ vanish x t D := mem.mpr fun _ hi => (mem_filter.mp hi).2
  have hit := ok t (by omega)
  rw [vanish,LinearMap.ker_eq_bot.mpr hit,Submodule.mem_bot] at zero
  exact congrArg Subtype.val zero

theorem rigid (ok : Ready (cost r k) x) (sub : T ⊆ range x)
    (inj : Function.Injective p) (nz : s.Nonempty) (few : s.card ≤ k)
    (a : P.totalDegree ≤ r) (b : Q.totalDegree ≤ r)
    (many : (bill (cost r k) : ℕ∞) <
      {y ∈ T | (read y P)^2 = (read y Q)^2 * product p s y}.encard) : P = 0 ∧ Q = 0 := by
  have deg := (low p s a b).trans (show cost r s.card ≤ cost r k by unfold cost; omega)
  have eq := detect ok sub deg (many.trans_le (encard_mono fun y h =>
    ⟨h.1,(relation p s P Q y).mpr h.2⟩))
  have q : Q = 0 := by
    by_contra ne
    obtain ⟨y,live⟩ := (nonzero ne 0).exists
    exact HeightApolloniusAmbient.ambient inj.injOn nz
      ⟨y,(HeightApolloniusForm.zero_iff 0).mpr rfl y,P,Q,live,
        fun z _ => (relation p s P Q z).mp (by rw [eq,map_zero])⟩
  exact ⟨sq_eq_zero_iff.mp (by simpa [cleared,q] using eq),q⟩

theorem strong {p : Fin (count k 0 n) → Space}
    (ok : Ready (cost r k) x) (sub : T ⊆ range x) (inj : Function.Injective p) :
    Strong p T r (bill (cost r k)) (code k 0 n) := by
  intro w wc nz P Q a b many
  have ne : (support w).Nonempty := card_pos.mp (lower wc nz)
  obtain ⟨left,right⟩ := rigid ok sub inj ne (by simpa using upper wc) a b many
  intro y _
  rw [left,right,map_zero]
  exact ⟨rfl,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryDetect
