import Mhd.Bridges.HallLayer.Wide
import Mhd.Generated.HallPencil

/-! Bounded contractions shared by both link completions. -/

namespace Mhd.LayerCertificate.Pencil

open Aeneas Aeneas.Std Result core.convert.num
open Mhd.Generated.HallPencil Wide

theorem signed_bound (x : I32) : |(FromI128I32.from x).val| ≤ (2 : ℤ) ^ 32 :=
  (i32_bound x).trans (by decide)

theorem determinant_spec {d t v : I128}
    (hd : |d.val| ≤ 2 ^ 32) (ht : |t.val| ≤ 2 ^ 32) (hv : |v.val| ≤ 2 ^ 32) :
    ∃ δ, determinant d t v = ok δ ∧ δ.val = d.val * v.val - t.val * t.val ∧
      |δ.val| ≤ 2 ^ 65 := by
  obtain ⟨a, ea, va, ha⟩ := product _ _ hd hv (by decide)
  obtain ⟨b, eb, vb, hb⟩ := product _ _ ht ht (by decide)
  obtain ⟨δ, eδ, vδ, hδ⟩ := difference _ _ ha hb (by decide)
  exact ⟨δ, by simp only [determinant, ea, eb, bind_tc_ok, eδ], by rw [vδ, va, vb], hδ⟩

theorem adjugate_spec {d t v a b c e : I128}
    (hd : |d.val| ≤ 2 ^ 32) (ht : |t.val| ≤ 2 ^ 32) (hv : |v.val| ≤ 2 ^ 32)
    (ha : |a.val| ≤ 2 ^ 32) (hb : |b.val| ≤ 2 ^ 32) (hc : |c.val| ≤ 2 ^ 32)
    (he : |e.val| ≤ 2 ^ 32) :
    ∃ j, adjugate d t v a b c e = ok j ∧
      j.val = v.val * a.val * c.val - t.val * (a.val * e.val + b.val * c.val) +
        d.val * b.val * e.val ∧ |j.val| ≤ 2 ^ 98 := by
  obtain ⟨va, e₁, v₁, h₁⟩ := product _ _ hv ha (by decide)
  obtain ⟨vac, e₂, v₂, h₂⟩ := product _ _ h₁ hc (by decide)
  obtain ⟨ae, e₃, v₃, h₃⟩ := product _ _ ha he (by decide)
  obtain ⟨bc, e₄, v₄, h₄⟩ := product _ _ hb hc (by decide)
  obtain ⟨s, e₅, v₅, h₅⟩ := Wide.sum _ _ h₃ h₄ (by decide)
  obtain ⟨ts, e₆, v₆, h₆⟩ := product _ _ ht h₅ (by decide)
  obtain ⟨k, e₇, v₇, h₇⟩ := difference _ _ h₂ h₆ (by decide)
  obtain ⟨db, e₈, v₈, h₈⟩ := product _ _ hd hb (by decide)
  obtain ⟨dbe, e₉, v₉, h₉⟩ := product _ _ h₈ he (by decide)
  obtain ⟨j, ej, vj, hj⟩ := Wide.sum _ _ h₇ h₉ (by decide)
  refine ⟨j, ?_, ?_, hj⟩
  · simp only [adjugate, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, ej, bind_tc_ok]
  · rw [vj, v₇, v₂, v₁, v₆, v₅, v₃, v₄, v₉, v₈]

end Mhd.LayerCertificate.Pencil
