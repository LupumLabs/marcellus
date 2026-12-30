import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPiece
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionProjective

/-! # A projective comparison on each occupied parameter interval

The shifted origin, radii and analytic extension may differ across
components. The extension agrees on the entire real component before
selecting zeros. Neither an absolute signal floor nor a bound on
the ratio of radii enters the count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTicket

open Electrostatics RayPruneSectionGraph RayPruneSectionTrace RayPruneSectionPiece
open RayPruneSectionProjective Set

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R : ℝ} {A T : Set ℝ} {row : ℝ → ℝ}

def Ticket (row : ℝ → ℝ) (A : Set ℝ) (d : ℕ) :=
  ∃ (c : ℝ) (s S : ℝ) (H : ℂ → ℂ), Moderate H s S d ∧
    ∀ u ∈ A, |u-c| ∈ Icc s S ∧ H ↑(u-c) = ↑(row u)

def Paid (row : ℝ → ℝ) (A : Set ℝ) (d : ℕ) :=
  ∀ v ∈ frontier A, Ticket row (connectedComponentIn A v) d

theorem piece (h : Ticket row A d) (sub : T ⊆ A) (zero : ∀ u ∈ T, row u = 0) :
    T.encard ≤ ↑(6*d+1 : ℕ) := by
  obtain ⟨c,s,S,H,moderate,agree⟩ := h
  let k (u : ℝ) := ((u-c : ℝ) : ℂ)
  have mono : Function.Injective k := fun _ _ hk =>
    sub_left_inj.mp (Complex.ofReal_injective hk)
  have hi : (k '' T).encard < ↑(2*(3*d+1) : ℕ) := by
    apply RayPruneSectionProjective.count moderate
    · rintro _ ⟨u,hu,rfl⟩
      simpa only [k,Complex.norm_real,Real.norm_eq_abs] using (agree u (sub hu)).1
    rintro _ ⟨u,hu,rfl⟩
    exact (agree u (sub hu)).2.trans (by rw [zero u hu,Complex.ofReal_zero])
  have low := (encard_le_encard_of_injOn (mapsTo_image k T) mono.injOn).trans_lt hi
  obtain ⟨_,l,eq,_⟩ := encard_le_coe_iff.mp low.le
  rw [eq,ENat.coe_lt_coe] at low
  rw [eq,ENat.coe_le_coe]
  omega

theorem scalar (h : Complete f r R) (pay : Paid row (patch f r R) d)
    (sub : T ⊆ patch f r R) (zero : ∀ u ∈ T, row u = 0) :
    T.encard ≤ ↑(4*(6*d+1) : ℕ) := by
  apply four h sub
  exact fun v hv => piece (pay v hv) inter_subset_right fun u hu => zero u hu.1

theorem spatial (h : Complete f r R) (pay : Paid row (patch f r R) d)
    {S : Set Space} (sub : S ⊆ strip f r R ∩ line f)
    (zero : ∀ y ∈ S, row (axial f y) = 0) :
    S.encard ≤ ↑(4*(6*d+1) : ℕ) := by
  apply (encard_le_encard_of_injOn (mapsTo_image (axial f) S)
    ((unique f).mono (sub.trans inter_subset_right))).trans
  apply scalar h pay (image_mono sub)
  rintro _ ⟨y,hy,rfl⟩
  exact zero y hy

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTicket
