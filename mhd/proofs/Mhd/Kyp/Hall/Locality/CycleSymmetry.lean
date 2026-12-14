import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ambient symmetry on even Hall cycles

The four channels live on the original `2*m` sites. Each channel has two
zero-sum constraints. Two consecutive rows of one parity share a forbidden
column of either parity through radius `m-3`. Testing the skew part on
differences of impulses then propagates equality along the entire parity class.
-/

namespace Mhd.HallCycle
noncomputable section

open Matrix

abbrev Index (m : ℕ) := Fin 4 × Fin (2 * m)
abbrev State (m : ℕ) := Index m → ℝ
abbrev Storage (m : ℕ) := Matrix (Index m) (Index m) ℝ

variable {m R : ℕ} {B D : Storage m}

/-- Physical distance, independent of the component labels. -/
def distance (i j : Index m) : ℕ :=
  let d := (i.2.val - j.2.val) + (j.2.val - i.2.val)
  min d (2 * m - d)

def Radius (R : ℕ) (B : Storage m) : Prop :=
  ∀ i j, R < distance i j → B i j = 0

def block (i : Index m) := (i.1, i.2.val % 2)

def mask (b : Fin 4 × ℕ) : State m := fun i => if block i = b then 1 else 0

/-- The parity sums vanish separately in every component. -/
def Live (x : State m) : Prop := ∀ b, mask b ⬝ᵥ x = 0

def Preserves (B : Storage m) : Prop := ∀ x, Live x → Live (B *ᵥ x)

def LiveSymm (B : Storage m) : Prop :=
  ∀ x y, Live x → Live y → x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y

def Agrees (B D : Storage m) : Prop := ∀ x, Live x → B *ᵥ x = D *ᵥ x

private theorem dist_swap (i j : Index m) : distance i j = distance j i := by
  unfold distance
  rw [add_comm]

private def diff (i j : Index m) : State m := Pi.single i 1 - Pi.single j 1

private theorem live_diff {i j : Index m} (h : block i = block j) : Live (diff i j) := by
  intro b
  simp [diff, dotProduct_sub, mask, h]

/-- The rectangular difference of the skew part vanishes within each pair
of component-parity blocks. No invariance of the transpose is required. -/
theorem LiveSymm.rectangle (hs : LiveSymm B) {i k j l : Index m}
    (hi : block i = block k) (hj : block j = block l) :
    (B i j - B j i) - (B k j - B j k) =
    (B i l - B l i) - (B k l - B l k) := by
  have h := hs _ _ (live_diff hi) (live_diff hj)
  simp only [diff, mulVec_sub, mulVec_single_one, sub_dotProduct, dotProduct_sub,
    single_dotProduct, dotProduct_single, one_mul, mul_one, Pi.sub_apply, col_apply] at h
  linarith only [h]

/-- Start at the antipode and, if needed, advance one more site to
hit the requested parity. Both sites are also far from the next row. -/
private theorem shared_far (hm : 3 ≤ m) (i j : Index m) :
    ∃ l, block l = block j ∧ m - 1 ≤ distance i l ∧
      ∀ k : Index m, k.2.val = i.2.val + 2 → m - 2 ≤ distance k l := by
  let t := i.2.val + m
  let s := if t % 2 = j.2.val % 2 then t else t + 1
  have hs : t ≤ s ∧ s ≤ t + 1 ∧ s % 2 = j.2.val % 2 := by
    unfold s
    split <;> omega
  let u := if s < 2 * m then s else s - 2 * m
  have hu : u < 2 * m ∧ u % 2 = j.2.val % 2 ∧ (u = s ∨ u + 2 * m = s) := by
    unfold t at hs
    unfold u
    split <;> omega
  refine ⟨(j.1, ⟨u, hu.1⟩), Prod.ext rfl hu.2.1, ?_, ?_⟩
  · simp only [distance, le_min_iff]
    unfold t at hs
    omega
  · intro k hk
    simp only [distance, le_min_iff]
    unfold t at hs
    omega

private theorem parity_constant (f : Index m → ℝ)
    (step : ∀ i k : Index m, i.1 = k.1 → k.2.val = i.2.val + 2 → f i = f k)
    (i j : Index m) (h : block i = block j) : f i = f j := by
  have reduce (n : ℕ) (hn : n < 2 * m) :
      f (i.1, ⟨n, hn⟩) = f (i.1, ⟨n % 2, by omega⟩) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn' : n < 2
      · congr 2
        exact Fin.ext (Nat.mod_eq_of_lt hn').symm
      · rw [← step (i.1, ⟨n - 2, by omega⟩) (i.1, ⟨n, hn⟩) rfl (by simp only; omega),
          ih (n - 2) (by omega) (by omega)]
        congr 2
        apply Fin.ext
        simp only
        omega
  obtain ⟨a, b⟩ := Prod.mk.inj h
  calc
    f i = _ := reduce i.2.val i.2.isLt
    _ = f (i.1, ⟨j.2.val % 2, by omega⟩) := by congr 2; exact Fin.ext b
    _ = _ := (reduce j.2.val j.2.isLt).symm
    _ = f j := by rw [a]

/-- In the universal range, bilinear symmetry on live inputs already
forces symmetry of the whole matrix, even without assuming preservation. -/
theorem ambient_of_live (hr : R + 3 ≤ m) (hb : Radius R B) (hs : LiveSymm B) :
    B.IsSymm := by
  have far (i l : Index m) (h : m - 2 ≤ distance i l) : B i l - B l i = 0 := by
    rw [hb i l (by omega), hb l i (by rw [dist_swap]; omega), sub_zero]
  apply IsSymm.ext
  intro j i
  obtain ⟨k, hk, hfar, _⟩ := shared_far (by omega) j i
  apply sub_eq_zero.mp
  refine (parity_constant (fun p => B p j - B j p) ?_ i k hk.symm).trans
    (far k j (by rw [dist_swap]; omega))
  intro p q hp hq
  obtain ⟨l, hl, hpl, hql⟩ := shared_far (by omega) p j
  apply sub_eq_zero.mp
  rw [hs.rectangle (Prod.ext hp (by change p.2.val % 2 = q.2.val % 2; omega)) hl.symm,
    far p l (by omega), far q l (hql q hq), sub_zero]

private theorem Agrees.entry (ha : Agrees B D) {i j l : Index m} (hj : block j = block l)
    (hb : B i l = 0) (hd : D i l = 0) : B i j = D i j := by
  have h := congrFun (ha _ (live_diff hj)) i
  simpa only [diff, mulVec_sub, mulVec_single_one, Pi.sub_apply, col_apply, hb, hd,
    sub_zero] using h

/-- Up to radius `m-2`, every row has a forbidden column of each parity.
A local realization is therefore uniquely determined by its restriction. -/
theorem unique_of_agrees (hm : 3 ≤ m) (hr : R + 2 ≤ m) (hb : Radius R B)
    (hd : Radius R D) (ha : Agrees B D) : B = D := by
  ext i j
  obtain ⟨l, hl, hfar, _⟩ := shared_far hm i j
  exact ha.entry hl.symm (hb i l (by omega)) (hd i l (by omega))

/-! ## A uniform two-channel obstruction

Pair sites 0 and 2 of channel 0 with their antipodes in channel 1. On live
inputs we use the symmetric matrix `u wᵀ + w uᵀ`, with `u = (1,-1)` on
the first pair and `w = (-1,-1,2)` on the second pair and one extra site.
Two terms acting only on the parity sums cancel the forbidden entries.
-/

namespace Obstruction

variable (hm : 3 ≤ m)

private def a : Index m := (0, ⟨0, by omega⟩)
private def b : Index m := (0, ⟨2, by omega⟩)
private def c : Index m := (1, ⟨m, by omega⟩)
private def d : Index m := (1, ⟨m + 2, by omega⟩)
private def e : Index m := (1, ⟨m - 2, by omega⟩)

private def u := diff (a hm) (b hm)
private def v := diff (c hm) (d hm)
private def w := diff (e hm) (c hm) + diff (e hm) (d hm)

private def exampleMatrix : Storage m :=
  vecMulVec (u hm) (w hm + mask (block (c hm))) +
    (vecMulVec (w hm) (u hm) + vecMulVec (v hm) (mask (block (a hm))))

private theorem ab : block (a hm) = block (b hm) := by simp [a, b, block]

private theorem cd : block (c hm) = block (d hm) := by
  simp only [block, c, d, Prod.mk.injEq, true_and]
  omega

private theorem ec : block (e hm) = block (c hm) := by
  simp only [block, e, c, Prod.mk.injEq, true_and]
  omega

private theorem live_u : Live (u hm) := live_diff (ab hm)

private theorem live_w : Live (w hm) := by
  intro r
  rw [w, dotProduct_add, live_diff (ec hm) r, live_diff ((ec hm).trans (cd hm)) r, add_zero]

private theorem action (x : State m) (hx : Live x) :
    exampleMatrix hm *ᵥ x = (w hm ⬝ᵥ x) • u hm + (u hm ⬝ᵥ x) • w hm := by
  ext i
  simp [exampleMatrix, add_mulVec, vecMulVec_mulVec, add_dotProduct, hx _, mul_comm]

private theorem preserves : Preserves (exampleMatrix hm) := by
  intro x hx r
  rw [action hm x hx, dotProduct_add, dotProduct_smul, dotProduct_smul,
    live_u hm r, live_w hm r, smul_zero, smul_zero, add_zero]

private theorem symmetric : LiveSymm (exampleMatrix hm) := by
  intro x y hx hy
  rw [action hm x hx, action hm y hy, dotProduct_add, add_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_comm x (u hm),
    dotProduct_comm x (w hm)]
  simp only [smul_eq_mul]
  ring

private theorem away {i j k : Index m} (h : block i = block j)
    (hk : block k ≠ block j) : diff i j k = 0 := by
  have hi : k ≠ i := by rintro rfl; contradiction
  have hj : k ≠ j := by rintro rfl; contradiction
  simp [diff, hi, hj]

private theorem w_poles : w hm (c hm) = -1 ∧ w hm (d hm) = -1 := by
  have hc : c hm ≠ e hm := by simp [c, e, Fin.ext_iff]; omega
  have hd : d hm ≠ e hm := by simp [d, e, Fin.ext_iff]; omega
  have h : c hm ≠ d hm := by simp [c, d, Fin.ext_iff]
  simp [w, diff, hc, hd, h, h.symm]

private theorem far_blocks {i j : Index m} (hi : block i = block (a hm))
    (hj : block j = block (c hm)) (h : m - 2 < distance i j) :
    (i = a hm ↔ j = c hm) ∧ (i = b hm ↔ j = d hm) := by
  simp only [block, a, c, Prod.mk.injEq] at hi hj
  simp only [distance, lt_min_iff] at h
  simp only [Prod.ext_iff, a, b, c, d, hi.1, hj.1, true_and, Fin.ext_iff]
  omega

private theorem far_pair (i j : Index m) (h : m - 2 < distance i j) :
    u hm i * (w hm j + mask (block (c hm)) j) = 0 ∧
    w hm j * u hm i + v hm j * mask (block (a hm)) i = 0 := by
  by_cases hi : block i = block (a hm)
  · by_cases hj : block j = block (c hm)
    · obtain ⟨h₁,h₂⟩ := far_blocks hm hi hj h
      have huv : u hm i = v hm j := by simp [u, v, diff, Pi.single_apply, h₁, h₂]
      rw [huv]
      simp only [mask, if_pos hi, if_pos hj]
      by_cases hc : j = c hm
      · rw [hc, (w_poles hm).1]
        constructor <;> ring
      by_cases hd : j = d hm
      · rw [hd, (w_poles hm).2]
        constructor <;> ring
      simp [v, diff, hc, hd]
    · have hd : block j ≠ block (d hm) := by rwa [← cd hm]
      simp [w, v, away (ec hm) hj, away ((ec hm).trans (cd hm)) hd, away (cd hm) hd,
        mask, hj]
  · have hu : u hm i = 0 := away (ab hm) (by rwa [← ab hm])
    simp [hu, mask, hi]

private theorem radius : Radius (m - 2) (exampleMatrix hm) := by
  intro i j h
  have h' := (far_pair hm j i (by rwa [dist_swap])).2
  simp only [exampleMatrix, Matrix.add_apply, vecMulVec_apply, Pi.add_apply,
    (far_pair hm i j h).1, h', add_zero]

private theorem unequal :
    exampleMatrix hm (a hm) (d hm) ≠ exampleMatrix hm (d hm) (a hm) := by
  have hu : u hm (a hm) = 1 := by simp [u, diff, a, b, Fin.ext_iff]
  have hv : v hm (d hm) = -1 := by simp [v, diff, c, d, Fin.ext_iff]
  have hu' : u hm (d hm) = 0 := away (ab hm) (by simp [block, b, d])
  have hv' : v hm (a hm) = 0 := away (cd hm) (by simp [block, a, d])
  norm_num [exampleMatrix, vecMulVec_apply, hu, hv, hu', hv', (w_poles hm).2, mask, cd hm]

private theorem no_extension (hd : Radius (m - 1) D) (ha : Agrees (exampleMatrix hm) D) :
    ¬ D.IsSymm := by
  have hac : distance (a hm) (c hm) = m := by simp [distance, a, c]; omega
  have hdb : distance (d hm) (b hm) = m := by simp [distance, d, b]; omega
  have hx := ha.entry (cd hm).symm (radius hm (a hm) (c hm) (by omega))
    (hd _ _ (by omega))
  have hy := ha.entry (ab hm) (radius hm (d hm) (b hm) (by omega)) (hd _ _ (by omega))
  intro hs
  exact unequal hm (hx.trans ((hs.apply _ _).trans hy.symm))

private theorem dense :
    ∃ D, Radius m D ∧ Agrees (exampleMatrix hm) D ∧ D.IsSymm := by
  refine ⟨vecMulVec (u hm) (w hm) + vecMulVec (w hm) (u hm), ?_, ?_, ?_⟩
  · intro i j h
    simp only [distance, lt_min_iff] at h
    omega
  · intro x hx
    rw [action hm x hx]
    ext i
    simp [add_mulVec, vecMulVec_mulVec, mul_comm]
  · apply IsSymm.ext
    intro i j
    simp only [Matrix.add_apply, vecMulVec_apply]
    ring

end Obstruction

open Obstruction

/-- For every even cycle of length at least six, some live-symmetric
restriction has a realization of radius `m-2` but requires full radius
for a symmetric realization. This is a representation result alone. -/
theorem extension_gap (hm : 3 ≤ m) :
    ∃ B : Storage m, Radius (m - 2) B ∧ Preserves B ∧ LiveSymm B ∧
      (∀ D, Radius (m - 1) D → Agrees B D → ¬ D.IsSymm) ∧
      ∃ D, Radius m D ∧ Agrees B D ∧ D.IsSymm :=
  ⟨exampleMatrix hm, radius hm, preserves hm, symmetric hm, fun _ => no_extension hm, dense hm⟩

/-- The sharp range for automatic symmetry, for arbitrary variable stencils. -/
theorem automatic_symmetry_iff (hm : 3 ≤ m) :
    (∀ B : Storage m, Radius R B → Preserves B → LiveSymm B → B.IsSymm) ↔
      R ≤ m - 3 := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨B, hb, hp, hs, hn, _⟩ := extension_gap hm
    exact hn B (fun i j hij => hb i j (by omega)) (fun _ _ => rfl)
      (h B (fun i j hij => hb i j (by omega)) hp hs)
  · exact fun hr _ hb _ hs => ambient_of_live (by omega) hb hs

end
end Mhd.HallCycle
