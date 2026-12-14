import Mhd.Kyp.Hall.Locality.PhysicalMarginScore

/-!
# Completing a trace budget

An unused budget can be spent by adding the same nonnegative amount
to every free lower diagonal. The complementary polynomials stay fixed.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Sampled Finset

private theorem pad_psd {y b f t : ℝ} {a : Columns} (hy : 0 < y) (ht : 0 ≤ t)
    (hp : (scaled y a b f).PSD) : (scaled y a b (f+t)).PSD := by
  have step {p q r u v : ℝ} (h : (Block.mk p q r).PSD) (hu : p ≤ u) (hv : r ≤ v) :
      (Block.mk u q v).PSD :=
    ⟨h.1.trans hu,h.2.1.trans hv,h.2.2.trans (mul_le_mul hu hv h.2.1 (h.1.trans hu))⟩
  have h := mul_nonneg hy.le ht
  exact ⟨step hp.1 (by linarith only [h]) (by linarith only [ht]),
    step hp.2 (by linarith only [h]) (by linarith only [ht])⟩

namespace Complement

variable {m R : ℕ} {b f : Fin (m/2) → ℝ} (h : Complement m R)

/-- Exact trace equality is optional when checking a completion. -/
theorem normalized_of_budget (hm : 2 ≤ m)
    (hp : ∀ i, (scaled (gap (m := m) i) (h.atNode i) (b i) (f i)).PSD)
    (ht : normalizedTrace m (h.tuple b f) ≤ 1) : h.normalized := by
  let t := (1-normalizedTrace m (h.tuple b f))/(4*↑(m/2:ℕ))
  have hn : 0 < (↑(m/2:ℕ):ℝ) := by exact_mod_cast (show 0 < m/2 by omega)
  have h₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ht) (by positivity)
  refine ⟨b,fun i => f i+t,fun i => pad_psd (gap_pos i) h₀ (hp i),?_⟩
  have hs : 4*↑(m/2:ℕ)*t = 1-normalizedTrace m (h.tuple b f) :=
    mul_div_cancel₀ _ (by positivity)
  rw [tuple_trace] at hs
  simp only [show ∀ i, 2*(f i+t)-b i = 2*f i-b i+2*t from fun i => by ring,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [hs]

end Complement
end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
