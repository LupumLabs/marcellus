import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.EntranceCount
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Dictionary
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Cutoff
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Tail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Constants
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.MassChain
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Detector
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Controls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.InertiaCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.InertiaCertificateControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceRows
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimForm
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimCongruence
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimAttained
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.TieCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.TieCertificateControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainSignature
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainContinuant
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainPeel
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimChains
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimCondensation
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimContinuants
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ContinuantControls

/-! Finite mode counts for quadratic forms. Take a finite-dimensional source space with
`QB = ‖P_B T ·‖²` and `QR = ‖P_R T ·‖²`, where `R = Rp ⊔ span φ ⊇ B`, `Rp ⟂ span φ` and the `Rp`
part of every reference image lies in `B`; let `2 ≤ s ≤ n` and the source dimension be at most
`21 n - 31`. Each of three premises, required for every `δ ∈ (0,1)`, bounds the count below
`1/4` by `235 n / s`: a subspace of codimension at most `48 + 136 a / √δ` whose sources carry
`TensorEntranceData` (`modeCount_le_235_of_entrance_data`); at most that many functionals whose
common solutions carry it (`modeCount_le_235_of_entrance_equations`, codimension by
`finrank_le_finrank_solutions_add`); or a `TensorEntranceFrame` with `entranceCount` at most
that bound (`modeCount_le_235_of_entrance_frames`, functionals and data constructed). The
`trace_deficit_le_357_of_entrance_*` theorems bound the trace deficit by `357 n / s` under the
same premises plus coordinates in which `QR` is the Euclidean sum of squares, hence positive
definite on the source space, and `QB` is diagonal with nonnegative weights. For the physical
five-cell pair the frame, with its entrance-count bound from the one-dimensional counts
`b_x, b_y` and its row-weight bound, needs the order-`k` assembly, which the repository does not
have. On a finite-dimensional space, if the shifted form has a symmetric matrix in linear
coordinates and a factor and weights leave a row-dominant residual, the count is at most the
number of negative weights (`InertiaCertificate.modeCount_le`; for rational data
`modeCount_le_of_check`); with zero residual, a right inverse and coordinates that are a linear
equivalence it equals that number. If a symmetric real matrix has `∑_{j ≠ i} |W i j| < |W i i|`
on every row, `sigPos` and `sigNeg` of its form are its numbers of positive and negative diagonal
entries (`inertia_of_signedDominant`). For integer `S` and a square integer `C`,
`IntCongruence.check` decides that `S` is symmetric and `Cᵀ S C` is so dominant; then, if
`QB x - c QR x = q⁻¹ (e x)ᵀ S (e x)` with `0 < q` and a linear equivalence `e`, the count is the
number of negative diagonal entries of `Cᵀ S C` (`IntCongruence.modeCount_eq_of_check`). The
form of the `37`-dimensional hat and bubble matrix `OneDim.xForm 12 300 _`, cast to `ℝ`, has
`sigPos = 12` and `sigNeg = 25` by this check in the kernel (`OneDim.xForm_12_inertia`). For a
symmetric real `S` of size `n`, `N` with `z` columns, `S N = 0` and `T N = h • 1` with `h ≠ 0`, and
`U` with `m` columns, `m + z = n` and `Uᵀ S U` signed dominant, `sigPos` and `sigNeg` of the form
of `S` are the numbers of positive and negative diagonal entries of `Uᵀ S U` and its radical has
dimension `z` (`inertia_of_nullComplement`). On a finite-dimensional space with `QR` positive
definite and `c < t`, `z` linearly independent vectors `v k` with `polar (QB - c QR) (v k) y = 0`
for every `y` give `modeCount QB QR c + z ≤ modeCount QB QR t` (`modeCount_add_null_le`). If every
`e i` with `i + 1 < r` is nonzero, the form of the symmetric tridiagonal `tridiag r a e` has
`sigNeg` the number of sign changes of the continuants `cont a e 0, ..., cont a e r` after deleting
zeros and a radical of dimension `1` if `cont a e r = 0` and `0` otherwise (`sigNeg_tridiag`; for
integer data `sigNeg_tridiag_int`); `peel` condenses one such chain attached to the rest through its
last coordinate. For `2 ≤ p`, `OneDim.xForm p Q _` is not tridiagonal in any ordering
(`OneDim.xForm_triangle`); for `3 ≤ p`, condensing its six bubble chains leaves a tridiagonal hat
block, and if each bubble chain has a nonzero last continuant and each condensed hat off-diagonal is
nonzero, `sigNeg` and the radical of its form cast to `ℝ` are read from seven continuant sequences
(`OneDim.xForm_continuants`). With positive weights that make the chains and the condensed hat block
integral, the same counts are read from integer continuants (`OneDim.xForm_integer_continuants`); in
the kernel this gives the inertia at dimensions `37`, `109`, `265` and `397`
(`OneDim.xForm_12_continuants` and the others of `OneDimContinuants`). The entries of `OneDim.xForm`
are closed formulas; no integral is formalized. -/
