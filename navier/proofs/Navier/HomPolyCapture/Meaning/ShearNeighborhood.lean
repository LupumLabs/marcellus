import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearColumnNeighborhood

/-!
# Outward endpoints of the cosine neighborhood replay

The Rust trial must account for every convolution and guard row.
The captured checker covers the fourteen endpoint comparisons only.
-/

namespace Navier.HomPolyCapture.Meaning.ShearNeighborhood

open Navier.Shear.Nonlinear Column LaunchTail Neighborhood

set_option autoImplicit false

/-- Two scalar defects, two weighted norms, centered maximum, curl
defect and mass, price, squared paid gradient, one minus tilt, then
omitted curl masses at radii 8, 12, 16 and 18. -/
def row (n cap : ℕ) : StrictRatio := ⟨n, 10^14, cap, 10^14⟩

def rows : List StrictRatio := [
  row 1571739 1600000, row 1950931 2000000,
  row 405086409738146 410000000000000, row 3244556552845380 3300000000000000,
  row 2001149361154236 2001200000000000, row 630513 700000,
  row 616126383660086 616200000000000, row 155723811705218 155724000000000,
  row 11939243046561 11940000000000, row 84348586416231 84360000000000,
  row 384522758 390000000, row 330 400, row 6 10, row 2 5]

private theorem pass {n cap : ℕ} (fit : (row n cap).Fits) (lt : n < cap) :
    (row n cap).Fits ∧ (row n cap).Accepted := by
  refine ⟨fit, ((row n cap).accepted_iff fit).mpr ?_⟩
  exact Nat.mul_lt_mul_of_pos_right lt (by decide : 0 < 10^14)

theorem accepted : ∀ p ∈ rows, p.Fits ∧ p.Accepted := by
  simp only [rows, List.forall_mem_cons]
  repeat' first | apply pass (by unfold StrictRatio.Fits; exact ⟨rfl,rfl,rfl,rfl⟩) (by decide)
                | constructor
  simp

theorem endpoint {n cap : ℕ} (entry : row n cap ∈ rows) :
    (n:ℝ)/10^14 < (cap:ℝ)/10^14 := by
  obtain ⟨fit,ok⟩ := accepted _ entry
  simpa only [row,Nat.cast_pow,Nat.cast_ofNat] using
    (row n cap).bound fit ok (by norm_num [row]) rfl

/-- An error certified by a trial row, before the outward comparison. -/
def Enclosed (x : ℝ) (cap : ℕ) := ∃ n, row n cap ∈ rows ∧ x ≤ (n:ℝ)/10^14

theorem Enclosed.bound {x : ℝ} {cap : ℕ} (h : Enclosed x cap) :
    x ≤ (cap:ℝ)/10^14 := by
  obtain ⟨_,entry,hx⟩ := h
  exact hx.trans (endpoint entry).le

/-- Transfer trial residuals through both scalar comparisons, including
the detector trace in the initial total field. -/
theorem transfer {T dp du dc U p C ep eU : ℝ} (peak : LinearPeak T)
    (det : Enclosed dp 1600000) (total : Enclosed du 2000000)
    (curl : Enclosed dc 700000) (field : Enclosed U 3300000000000000)
    (passive : Enclosed p 410000000000000) (mass : Enclosed C 616200000000000)
    (hp : ep ≤ 13*dp) (hu : eU ≤ 13*(du + ep/0.384))
    (pos : 0 ≤ U ∧ 0 ≤ p ∧ 0 ≤ ep ∧ 0 ≤ eU) :
    ep ≤ 0.000000208 ∧ eU ≤ 0.00000731 ∧
    curlError T dc U p eU ep ≤ 0.00006 ∧
    (C + curlError T dc U p eU ep)/2 ≤ 3.082 := by
  obtain ⟨hU,hp',he,hf⟩ := pos
  have h := scalar_errors (ep := ep) (eU := eU)
    (by linarith only [hp,det.bound]) (by linarith only [hu,total.bound])
  have b : curlError T dc U p eU ep ≤ 0.00006 := by
    refine le_trans ?_ (curl_budget peak)
    unfold curlError load
    have time := peak.mem.1
    have hv := h.1
    have hw := h.2.1
    gcongr
    all_goals linarith only [curl.bound,field.bound,passive.bound]
  exact ⟨h.1,h.2.1,b,by linarith only [mass.bound,b]⟩

end Navier.HomPolyCapture.Meaning.ShearNeighborhood

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNeighborhood.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNeighborhood.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNeighborhood.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNeighborhood.endpoint

/-- info: 'Navier.HomPolyCapture.Meaning.ShearNeighborhood.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearNeighborhood.transfer
