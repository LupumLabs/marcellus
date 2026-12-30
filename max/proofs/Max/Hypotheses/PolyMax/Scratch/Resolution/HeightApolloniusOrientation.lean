import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheetCount

/-! # Choosing the physical sheet using only spatial polynomial signs

Every squared source distance is a rational square times a product
of squared reference distances. These are cleared identities at
selected observations. The reference points need not be physical
sources, or distinct. On the live locus the sign of the numerator
times denominator fixes the physical unsquared relation. This step
does not assert that an arbitrary signed square root has that sign.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOrientation

open HeightApolloniusJet HeightApolloniusRestriction HeightApolloniusCost
open HeightApolloniusSpace HeightApolloniusRadii HeightApolloniusSubstitute
open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

structure Frame (n b d : ℕ) where
  ref : Fin b → Space
  mask : Fin n → Finset (Fin b)
  num : Fin n → Poly
  den : Fin n → Poly
  left : ∀ i, (num i).totalDegree ≤ d
  right : ∀ i, (den i).totalDegree ≤ d

variable {n b d : ℕ} {p : Fin n → Space} {y : Space} {J : Type*} {x : J → Space}
  {F : Frame n b d} {σ : Set (Fin n)}

def mass (F : Frame n b d) (i : Fin n) (y : Space) :=
  ∏ j ∈ F.mask i, dist y (F.ref j)

def Law (F : Frame n b d) (p : Fin n → Space) (y : Space) :=
  ∀ i, (read y (F.den i) * dist y (p i))^2 = (read y (F.num i) * mass F i y)^2

def Live (F : Frame n b d) (y : Space) := ∀ i, read y (F.den i) ≠ 0

def selector (F : Frame n b d) (i : Fin n) := F.num i * F.den i

def label (F : Frame n b d) (y : Space) := {i | 0 < read y (selector F i)}

theorem degree (F : Frame n b d) (i : Fin n) : (selector F i).totalDegree ≤ 2*d := by
  rw [two_mul]
  exact (totalDegree_mul ..).trans (Nat.add_le_add (F.left i) (F.right i))

theorem positive (h : Law F p y) (ok : Live F y) (off : ∀ j, y ≠ p j) (i : Fin n) :
    read y (selector F i) ≠ 0 ∧ 0 < mass F i y := by
  have q := ok i
  have a : (read y (F.num i) * mass F i y)^2 ≠ 0 :=
    (h i).symm.trans_ne (pow_ne_zero _ (mul_ne_zero q (dist_ne_zero.mpr (off i))))
  have ne : read y (F.num i) * mass F i y ≠ 0 := fun z => a (by rw [z]; norm_num)
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp ne
  rw [selector,map_mul]
  exact ⟨mul_ne_zero u q,lt_of_le_of_ne
    (prod_nonneg fun _ _ => dist_nonneg) (Ne.symm v)⟩

private theorem orient {a b c t : ℝ} (hc : 0 < c) (ht : 0 < t) (nz : b ≠ 0)
    (eq : (b*c)^2 = (a*t)^2) :
    b*c = (if 0 < a*b then (1:ℝ) else -1)*(a*t) := by
  have test : 0 < (a*t)*(b*c) ↔ 0 < a*b := by
    rw [show a*t*(b*c) = a*b*(t*c) by ring,mul_pos_iff_of_pos_right (mul_pos ht hc)]
  have pos : 0 < (a*t)^2 := eq ▸ sq_pos_iff.mpr (mul_ne_zero nz hc.ne')
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same | neg
  · have sign := test.mp (by rw [same,← sq]; exact pos)
    rw [if_pos sign,one_mul,same]
  have sign : ¬ 0 < a*b := fun h => by
    have z := test.mpr h
    rw [neg,mul_neg,← sq] at z
    exact (neg_neg_of_pos pos).not_ge z.le
  rw [if_neg sign,neg_one_mul,neg]

theorem paid (same : ∀ z, label F (x z) = σ)
    (live : ∀ z, Live F (x z)) (law : ∀ z, Law F p (x z))
    (off : ∀ z i, x z ≠ p i) :
    Paid p F.ref x (fun i z => read (x z) (F.den i)) (d+b) := by
  classical
  intro i
  refine ⟨enlarge (polynomial (F.right i)) (Nat.le_add_right ..),?_⟩
  have low : Cost F.ref x b (fun z => mass F i (x z)) :=
    enlarge (product (F.mask i) (F := fun j z => dist (x z) (F.ref j))
      (fun j _ => radius j)) (by simpa using card_le_univ (F.mask i))
  let c : ℝ := if i ∈ σ then 1 else -1
  apply change (HeightApolloniusCost.scale c (times (polynomial (F.left i)) low))
  intro z
  have eq := orient (dist_pos.mpr (off z i)) (positive (law z) (live z) (off z) i).2
    (live z i) (law z i)
  have test : i ∈ σ ↔ 0 < read (x z) (F.num i) * read (x z) (F.den i) := by
    rw [← same z]
    simp [label,selector]
  simpa only [c,test] using eq.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOrientation
