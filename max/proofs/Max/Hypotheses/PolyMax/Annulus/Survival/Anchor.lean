import Max.Hypotheses.PolyMax.Annulus.Control
import Max.Hypotheses.PolyMax.Annulus.Equations

/-! # Comparison with one protected distance

A single marked column gives an upper comparison for every complex radius
and a lower comparison for all but at most one physical radius.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

open Filter Topology Finset Distance

set_option autoImplicit false

variable {n : ℕ}

/-- The selector of the protected label. -/
def single (o : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => o, fun _ _ _ => Subsingleton.elim ..⟩

@[simp] theorem single_apply (o : Fin n) (i : Fin 1) : single o i = o := rfl

abbrev Anchor (p : Fin n → Space) (q : Fin n → ℝ) (o : Fin n) (M : ℝ) :=
  Controlled p q (single o) M

variable {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}

/-- Including the anchor and the column at infinity suffices to test
the difference of two arbitrary sites. -/
theorem pair_separation (hm : 0 ≤ M) (mark : Marked p M o) {i j : Fin n} (ne : i ≠ j) :
    1 ≤ M * dist (p i) (p j) := by
  let c (k : Fin n) : ℂ := if k = i then 1 else if k = j then -1 else 0
  let b := (lift (coords (p j))).2.2 - (lift (coords (p i))).2.2
  have card : (insert o ({i,j} : Finset (Fin n))).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (by simp [ne]))
  have h := mark.three _ (mem_insert_self _ _) card c i (by simp) b
  have cut : ∑ k ∈ ({i,j} : Finset (Fin n)), c k • lift (coords (p k)) =
      ∑ k ∈ insert o ({i,j} : Finset (Fin n)), c k • lift (coords (p k)) := by
    refine sum_subset (subset_insert _ _) fun k _ hk => ?_
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [c, hk.1, hk.2]
  rw [← cut, sum_pair ne] at h
  have e : b • column p none + (c i • lift (coords (p i)) + c j • lift (coords (p j))) =
      (0, coords (p i) - coords (p j), 0) := by
    simp [c, ne.symm, column, b, lift, ← sub_eq_add_neg]
  rw [e, Prod.norm_def, Prod.norm_def] at h
  have le : ‖coords (p i) - coords (p j)‖ ≤ dist (p i) (p j) := by
    rw [dist_eq_norm, show coords (p i) - coords (p j) = coords (p i - p j) by
      ext k; simp [coords]]
    exact coords_le _
  exact le_trans (by simpa [c] using h) (mul_le_mul_of_nonneg_left le hm)

private theorem physical (two : 2 ≤ M) (sites : ∀ i, ‖p i‖ ≤ M^4)
    (mark : Marked p (M^4) o) (x : Space) (i j : Fin n) (ne : i ≠ j) :
    dist x (p o)^2 ≤ M^800 * max (dist x (p i)^2) (dist x (p j)^2) := by
  have hm : 0 < M := by linarith
  let d := max (dist x (p i)) (dist x (p j))
  have hd : 0 ≤ d := le_trans dist_nonneg (le_max_left ..)
  have lo : 1 ≤ M^4 * (2*d) := by
    apply (pair_separation (by positivity) mark ne).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [two_mul]
    exact (dist_triangle (p i) x (p j)).trans (add_le_add
      (by rw [dist_comm]; exact le_max_left ..) (le_max_right ..))
  have t : dist x (p o) ≤ M^400 * d := by
    calc
      _ ≤ d + (M^4 + M^4) := (dist_triangle x (p i) (p o)).trans
        (add_le_add (le_max_left ..) ((dist_le_norm_add_norm ..).trans
          (add_le_add (sites i) (sites o))))
      _ ≤ (1 + 4*M^8) * d := by
        linarith only [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ M^4)]
      _ ≤ M^400 * d := by
        have h₁ : 1 ≤ M := by linarith
        apply mul_le_mul_of_nonneg_right _ hd
        calc
          _ ≤ 5 * M^8 := by linarith [one_le_pow₀ (n := 8) h₁]
          _ ≤ M^3 * M^8 := by gcongr; nlinarith [pow_le_pow_left₀ (by norm_num) two 3]
          _ = M^11 := by ring
          _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  apply (pow_le_pow_left₀ dist_nonneg t 2).trans_eq
  rw [mul_pow, ← pow_mul, show 400 * 2 = 800 by decide]
  congr 1
  rcases le_total (dist x (p i)) (dist x (p j)) with e|e
  · rw [show d = _ from max_eq_right e, max_eq_right (pow_le_pow_left₀ dist_nonneg e 2)]
  rw [show d = _ from max_eq_left e, max_eq_left (pow_le_pow_left₀ dist_nonneg e 2)]

/-- Uniform comparisons after small changes of the sites and strengths.
The complex bound also holds throughout the multiplicative box. -/
theorem Anchor.near (h : Anchor p q o M) :
    ∀ᶠ w in 𝓝 p, (∀ᶠ a in 𝓝 (fun i => (q i : ℂ)), ∀ b, Box n a b →
      ∀ z, Lift.system w b z = 0 → ∀ i,
        ‖Lift.radii z i‖^2 ≤ M^800 * ‖Lift.radii z o‖^2) ∧
      (∀ (x : Space) (i j : Fin n), i ≠ j →
        dist x (w o)^2 ≤ M^800 * max (dist x (w i)^2) (dist x (w j)^2)) := by
  have big : M ≤ M^4 := le_self_pow₀ (by linarith [h.two]) (by decide)
  filter_upwards [h.nearby] with w hw
  have mark : Marked w (M^4) o := hw.2 0
  refine ⟨?_, physical h.two hw.1 mark⟩
  filter_upwards [h.strengths (Nat.zero_lt_of_lt o.isLt)] with a ha b box z hz i
  obtain ⟨nz, spread⟩ := ha b box 0
  rw [show M^800 = (M^4)^200 by rw [← pow_mul]]
  exact distance_bound_marked (h.two.trans big) (h.size.trans big) hw.1 o mark
    nz spread (x := z ∘ Sum.inl) (r := Lift.radii z)
    (Lift.squares hz) (Lift.nonzero hz) (Lift.force hz) i

end Max.Hypotheses.PolyMax.Annulus.Survival
