import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightGrid
import Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionSigns

/-! # Least bit size of an all-sign regular integer maximizer

Minimize h ≥ n among integer arrays of coordinate and charge magnitude
at most 2^h attaining the ordinary maximum on the reference sheet and
regular and nonneutral on every sheet. The total count over all signings
is unconstrained. No minimization over full fibres is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

open Challenge Chamber Electrostatics LiftInteger

set_option autoImplicit false
noncomputable section

variable {n h : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}

structure Candidate (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) (h : ℕ) : Prop
    extends HeightData.Data a q h where
  regular : AllGood (Height.parameters (sites a) (charges q))
  initial : {x | Equilibrium (sites a) (charges q) x}.encard = maxCount n

theorem grid (n : ℕ) [NeZero n] :
    ∃ q a, Candidate (n := n) q a (2 ^ HeightExponent.power n) := by
  have hn := NeZero.pos n
  obtain ⟨p, bd, _, g, r⟩ := HeightGrid.record hn
  obtain ⟨u, a, small, box, reg, same, _⟩ := integer_all (HeightGrid.positive n) bd g
  have le : n ≤ 2 ^ HeightExponent.power n :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold HeightExponent.power; omega))
  refine ⟨u, a, ⟨Nat.two_pow_pos _, le, fun i j => (box i j).trans (HeightGrid.bound n),
    fun i => (small i).trans (HeightGrid.bound n)⟩, reg, ?_⟩
  have eq := congrFun same (fun _ => true)
  rw [spectrum_id, spectrum_id, charges_parameters, positions_parameters] at eq
  have roots : {x | Equilibrium (sites a) (charges u) x} =
      equilibria (charges u) (sites a) := Set.ext fun _ => Challenge.mem_iff.symm
  rw [roots]
  exact eq.trans r

theorem exists_height (n : ℕ) [NeZero n] : ∃ h q a, Candidate (n := n) q a h :=
  ⟨_, grid n⟩

open Classical in
def bits (n : ℕ) [NeZero n] := Nat.find (exists_height n)

def scale (n : ℕ) [NeZero n] := Nat.clog 2 (bits n)

theorem minimum (n : ℕ) [NeZero n] : ∃ q a, Candidate (n := n) q a (bits n) := by
  classical
  exact Nat.find_spec (exists_height n)

theorem minimal (c : Candidate q a h) : bits n ≤ h := by
  classical
  exact Nat.find_min' (exists_height n) ⟨_, _, c⟩

theorem lower (n : ℕ) [NeZero n] : n ≤ bits n := by
  obtain ⟨_, _, c⟩ := minimum n
  exact c.count

theorem bounded (n : ℕ) [NeZero n] : bits n ≤ 2 ^ scale n :=
  Nat.le_pow_clog (by decide) _

theorem upper (n : ℕ) [NeZero n] : scale n ≤ HeightExponent.power n := by
  obtain ⟨_, _, c⟩ := grid n
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (minimal c)

theorem signed (c : Candidate q a h) (s : Sheet.Signs n) :
    let r := PrecisionSigns.change q s
    HeightData.Data a r h ∧ (∃ i, r i ≠ 0) ∧
      ∀ x, Equilibrium (sites a) (charges r) x → Nondegenerate (sites a) (charges r) x := by
  have good : Good (Height.parameters (sites a) (Sheet.charges (charges q) s)) := c.regular s
  unfold LiftInteger.charges at good
  rw [← PrecisionSigns.cast] at good
  have nz : (PrecisionSigns.change q s 0 : ℝ) ≠ 0 := good.active _
  exact ⟨⟨c.positive, c.count, c.coord, fun i =>
    (PrecisionSigns.size q s i).trans_le (c.charge i)⟩, ⟨0, Int.cast_ne_zero.mp nz⟩,
    good.regular⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum
