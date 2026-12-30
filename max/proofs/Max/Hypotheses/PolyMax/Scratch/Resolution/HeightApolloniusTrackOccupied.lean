import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackBits

/-! # Reference-rank demand on all occupied positions of a hard table

An arbitrary subset of the union of starting and arrival positions
is allowed, with overlaps counted once. Choose the laws and reference
sites after that selection. With subexponential degrees and subset
size exceeding 2^u, the short frame needs more than (1−1/m)u radii.
The degree and size quantifiers hold simultaneously on every table.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackOccupied

open SignSpread SignSpread.DeleteWitness SignSpread.Rates SignSpread.ArcColumn
open HeightApolloniusRate HeightApolloniusPanel HeightApolloniusOrientation
open HeightApolloniusTrackUnion HeightApolloniusTrackBits Filter

set_option autoImplicit false
noncomputable section

variable {n b d u m e : ℕ}

theorem rows [NeZero n] {A : Table n} (h : Hard A d) :
    Rows A.p A.q (occupied A) := by
  rintro _ ⟨j,hj,x,hx,rfl⟩
  cases j with
  | none => exact Or.inl (h.2.2.2.2.2.2.2 x hx).1
  | some i => exact Or.inr ⟨i,event h hx (selected.mp hj)⟩

theorem ratio (hm : 0 < m) (he : 2048*m ≤ e) (hu : e/4 ≤ u)
    (cap : u < b+33+13*(e/(128*m))) : (m-1)*u < m*b := by
  have pay := Nat.mul_div_le e (128*m)
  rw [mul_assoc] at pay
  have le := Nat.mul_lt_mul_of_pos_left cap hm
  rw [mul_add,mul_add,mul_left_comm m 13,mul_comm m 33] at le
  rw [Nat.sub_mul,one_mul]
  have base := Nat.le_mul_of_pos_left u hm
  omega

theorem all {D : ℕ → ℕ} (slow : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ S : Finset Space, (S : Set Space) ⊆ occupied A →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → 2^u < S.card →
      ∀ r ≤ D n, ∀ b : ℕ, ∀ F : Frame n b r, HeightApolloniusDemandBits.Valid F A.p S →
        (m-1)*u < m*b := by
  have pos : 0 < 64*d*(128*m) := by positivity
  filter_upwards [slow _ pos,Rate.poly 1 _ 1 pos,
    eventually_ge_atTop (2048*m*(64*d))] with n low enough scale
  rw [one_mul,pow_one,← Nat.div_div_eq_div_mul] at enough
  rw [← Nat.div_div_eq_div_mul] at low
  intro inst A hard S sub k uk ku pop r hr a G ok
  have he : 2048*m ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr scale
  have room : 49+25*(depth n d/(128*m)) ≤ k := by
    have div : depth n d/(128*m) ≤ depth n d/128 :=
      Nat.div_le_div_left (by omega) (by decide)
    omega
  have paid : Rows A.p A.q S := fun x hx => rows hard x (sub hx)
  exact ratio hm he uk (needed ok paid pop room enough
    (hr.trans low) (ku.trans (Nat.div_le_self ..)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackOccupied
