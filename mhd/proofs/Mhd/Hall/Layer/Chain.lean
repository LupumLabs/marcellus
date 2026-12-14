import Mhd.Hall.Layer.Data

/-!
# Ordered chains of the centered Hall stencil

An edge advances by two grid sites and samples its middle site. The even grid
has two cycles, and the odd grid has one cycle making two physical laps.
The flux at chain index `i` enters node `i`, so edge `i` carries flux `i+1`.
-/

namespace Mhd.HallLayer.Chain

def count (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else n

def center (n start i : ℕ) : ℕ := (start + 2 * i + 1) % n

def Valid (n start : ℕ) : Prop := start = 0 ∨ (n % 2 = 0 ∧ start = 1)

variable {n : ℕ} (hn : 3 ≤ n) (start : ℕ)

def node (i : ℕ) : Fin n := ⟨(start + 2 * i) % n, Nat.mod_lt _ (by omega)⟩

def link (i : ℕ) : Fin n := ⟨center n start i, Nat.mod_lt _ (by omega)⟩

private theorem rotate (x : ℕ) :
    finRotate n ⟨x % n, Nat.mod_lt _ (by omega)⟩ =
      ⟨(x + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext
  rw [finRotate_apply, Fin.add_def]
  exact (Nat.add_mod x 1 n).symm

theorem rotate_node (i : ℕ) : finRotate n (node hn start i) = link hn start i :=
  rotate hn _

theorem rotate_link (i : ℕ) : finRotate n (link hn start i) = node hn start (i + 1) := by
  unfold link center node
  rw [rotate hn]
  apply Fin.ext
  change (start + 2 * i + 1 + 1) % n = (start + 2 * (i + 1)) % n
  rw [show start + 2 * i + 1 + 1 = start + 2 * (i + 1) by omega]

theorem node_period (i : ℕ) : node hn start (i + count n) = node hn start i := by
  apply Fin.ext
  change (start + 2 * (i + count n)) % n = (start + 2 * i) % n
  unfold count
  split
  · rw [show start + 2 * (i + n / 2) = start + 2 * i + n by omega, Nat.add_mod_right]
  · rw [show start + 2 * (i + n) = start + 2 * i + n + n by omega,
      Nat.add_mod_right, Nat.add_mod_right]

theorem link_period (i : ℕ) : link hn start (i + count n) = link hn start i := by
  rw [← rotate_node, ← rotate_node, node_period]

private theorem mod_two_laps {x j : ℕ} (hx : x < 2 * n) (hj : j < n) :
    x % n = j ↔ x = j ∨ x = j + n := by
  by_cases h : x < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x), Nat.mod_eq_of_lt (by omega : x - n < n)]
    omega

/-- Each site occurs once among the nodes of the declared chains. -/
theorem node_coverage (j : Fin n) :
    ∃! p : ℕ × ℕ, Valid n p.1 ∧ p.2 < count n ∧ node hn p.1 p.2 = j := by
  have spec (s i : ℕ) :
      (Valid n s ∧ i < count n ∧ node hn s i = j) ↔
      (Valid n s ∧ i < count n ∧ (s + 2 * i = j.val ∨ s + 2 * i = j.val + n)) := by
    apply and_congr_right
    intro hs
    apply and_congr_right
    intro hi
    rw [Fin.ext_iff]
    apply mod_two_laps _ j.isLt
    unfold Valid at hs
    unfold count at hi
    split at hi <;> omega
  by_cases h : n % 2 = 0
  · refine ⟨(j.val % 2, j.val / 2), (spec _ _).mpr ?_, ?_⟩
    · simp only [Valid, count, if_pos h]
      omega
    · rintro ⟨s, i⟩ hp
      have hp' := (spec s i).mp hp
      simp only [Valid, count, if_pos h] at hp'
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · let m := if j.val % 2 = 0 then j.val / 2 else (j.val + n) / 2
    refine ⟨(0, m), (spec 0 m).mpr ?_, ?_⟩
    · refine ⟨Or.inl rfl, ?_⟩
      simp only [count, if_neg h, m]
      split <;> omega
    · rintro ⟨s, i⟩ hp
      have hp' := (spec s i).mp hp
      simp only [Valid, count, if_neg h] at hp'
      apply Prod.ext
      · dsimp
        omega
      · dsimp [m]
        split <;> omega

include hn in
/-- Each material sample occurs on exactly one forward link. -/
theorem center_coverage (j : Fin n) :
    ∃! p : ℕ × ℕ, Valid n p.1 ∧ p.2 < count n ∧ center n p.1 p.2 = j.val := by
  have spec (s i : ℕ) : center n s i = j.val ↔ node hn s i = (finRotate n).symm j := by
    change (link hn s i).val = j.val ↔ _
    rw [← Fin.ext_iff, ← rotate_node, Equiv.apply_eq_iff_eq_symm_apply]
  simp_rw [spec]
  exact node_coverage hn _

/-- On the odd cover the first seam joins the last even node to node one,
sampling material at zero. The second seam returns from `n - 2` to zero. -/
theorem odd_seams (hodd : n % 2 = 1) :
    (node hn 0 (n / 2)).val = n - 1 ∧ center n 0 (n / 2) = 0 ∧
    (node hn 0 (n / 2 + 1)).val = 1 ∧
    (node hn 0 (n - 1)).val = n - 2 ∧ center n 0 (n - 1) = n - 1 ∧
    (node hn 0 n).val = 0 := by
  have hc := node_period hn 0 0
  simp [count, hodd] at hc
  rw [hc]
  simp only [node, center]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [mod_two_laps (by omega) (by omega)]
    omega

noncomputable section

def pull (u : Fin n → ℝ) (i : ℕ) : ℝ := u (node hn start i)

def incoming (k u : Fin n → ℝ) (i : ℕ) : ℝ :=
  flux k u ((finRotate n).symm (node hn start i))

def resistance (k : Fin n → ℝ) (i : ℕ) : ℝ := (k (link hn start i))⁻¹

variable (k u : Fin n → ℝ)

theorem pull_close : pull hn start u (count n) = pull hn start u 0 := by
  exact congrArg u (by simpa using node_period hn start 0)

theorem incoming_close : incoming hn start k u (count n) = incoming hn start k u 0 := by
  have h : node hn start (count n) = node hn start 0 := by simpa using node_period hn start 0
  rw [incoming, incoming, h]

theorem forward_flux (i : ℕ) :
    incoming hn start k u (i + 1) = flux k u (link hn start i) := by
  rw [incoming, ← rotate_link, Equiv.symm_apply_apply]

theorem balance (i : ℕ) :
    incoming hn start k u i - incoming hn start k u (i + 1) =
      -pull hn start (bend k u) i := by
  rw [forward_flux, ← rotate_node, incoming, pull, bend, neg_sub]

/-- The outgoing flux uses the material between the two chain nodes. -/
theorem forward_law (i : ℕ) :
    incoming hn start k u (i + 1) =
      k (link hn start i) * (pull hn start u (i + 1) - pull hn start u i) := by
  rw [forward_flux, flux, rotate_link, ← rotate_node, Equiv.symm_apply_apply]
  rfl

theorem drop (i : ℕ) (hk : k (link hn start i) ≠ 0) :
    pull hn start u (i + 1) - pull hn start u i =
      resistance hn start k i * incoming hn start k u (i + 1) := by
  rw [forward_law, resistance, inv_mul_cancel_left₀ hk]

/-- A separate periodic closure of the even and odd subarrays would give zero
flux on each for this parity field. The actual odd-grid seam carries unit flux. -/
theorem odd_seam_flux (hodd : n % 2 = 1) :
    incoming hn 0 (fun _ ↦ 1) (fun j ↦ if j.val % 2 = 0 then 0 else 1) (n / 2 + 1) = 1 := by
  obtain ⟨hleft, _, hright, _⟩ := odd_seams hn hodd
  rw [forward_law, pull, pull, hleft, hright]
  simp [show (n - 1) % 2 = 0 by omega]

end

end Mhd.HallLayer.Chain
