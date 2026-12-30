import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMix

/-! # Exponent demand on simultaneous physical observations

At a subexponential degree schedule and u in the prescribed linear
range, more than 2^u observations per direction on average force
more than (1−1/m)u reference radii. The reversal table, when used,
occupies one extra index. Each position may come from a different
regular starting sample and no shared approach time is imposed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayRate

open SignSpread SignSpread.DeleteWitness SignSpread.Rates HeightApolloniusRate
open HeightApolloniusRayMix HeightApolloniusOrientation HeightApolloniusDemandBits
open Diagonal Diagonal.Level Diagonal.RayDirection Diagonal.RayTransverse Filter

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n d b m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}

def Arrival (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) :=
  c ≠ 0 ∧ Transverse p q c x ∧ ∃ k, ∃ z : Fin k → Space, ∃ s : Sample p q 0 z, Accessible c s x

theorem lane_of_arrival (hit : Arrival p q c x) : lane p q (some c) x := by
  obtain ⟨ne,tr,_,_,_,a⟩ := hit
  exact ⟨ne,HeightApolloniusRayReach.actual a ne tr,tr⟩

theorem all {D : ℕ → ℕ} (slow : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) J S, Covers p q J S →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → J.card * 2^u < S.card →
      ∀ r ≤ D n, ∀ b : ℕ, ∀ F : Frame n b r, Valid F p S → (m-1)*u < m*b := by
  have pos : 0 < 64*d*(128*m) := by positivity
  filter_upwards [slow _ pos,Rate.poly 1 _ 1 pos,
    eventually_ge_atTop (2048*m*(64*d))] with n low enough scale
  rw [one_mul,pow_one,← Nat.div_div_eq_div_mul] at enough
  rw [← Nat.div_div_eq_div_mul] at low
  intro p q J S ev k uk ku pop r hr a G ok
  have he : 2048*m ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr scale
  have room : 49+25*(depth n d/(128*m)) ≤ k := by
    have div : depth n d/(128*m) ≤ depth n d/128 :=
      Nat.div_le_div_left (by omega) (by decide)
    omega
  have floor : 5 ≤ depth n d/(128*m) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 128*m)).mpr (by omega)
  exact HeightApolloniusTrackOccupied.ratio hm he uk
    (HeightApolloniusRayMix.needed ev ok pop floor room enough
      (hr.trans low) (ku.trans (Nat.div_le_self ..)))

theorem single {D : ℕ → ℕ} (slow : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (S : Finset Space),
      (∀ y ∈ S, Arrival p q c y) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → 2^u < S.card →
      ∀ r ≤ D n, ∀ b : ℕ, ∀ F : Frame n b r, Valid F p S → (m-1)*u < m*b := by
  filter_upwards [all slow hd hm] with n pay
  intro p q c S hit u low high pop
  apply pay p q {some c} S _ u low high (by simpa using pop)
  exact fun y hy => ⟨_,Finset.mem_singleton_self _,lane_of_arrival (hit y hy)⟩

theorem joint {D : ℕ → ℕ} (slow : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ (C S : Finset Space),
      (∀ y ∈ S, y ∈ HeightApolloniusPanel.occupied A ∨ ∃ c ∈ C, Arrival A.p A.q c y) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → (C.card+1) * 2^u < S.card →
      ∀ r ≤ D n, ∀ b : ℕ, ∀ F : Frame n b r, Valid F A.p S → (m-1)*u < m*b := by
  filter_upwards [all slow hd hm] with n pay
  intro inst A hard C S hit u low high pop
  let J := insert none (C.image some)
  have sz : J.card ≤ C.card+1 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
  apply pay A.p A.q J S _ u low high ((Nat.mul_le_mul_right _ sz).trans_lt pop)
  intro y hy
  rcases hit y hy with old|⟨c,hc,arr⟩
  · exact ⟨none,Finset.mem_insert_self ..,HeightApolloniusTrackOccupied.rows hard y old⟩
  exact ⟨some c,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc),lane_of_arrival arr⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayRate
