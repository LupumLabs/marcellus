//! Input words of the sharp drift certificate. Every word is an IEEE binary64
//! bit pattern read as the exact rational it denotes.
use super::NODES;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::IntervalWordsV1;

/// Caller premises. Every acceptance is conditional on them; the kernel
/// checks their form (finite, positive, ordered), the pi words against the
/// decimals of Lean `PiSeparated` (so `pi_lo <= pi <= pi_hi` is a checked
/// row, not a premise) and the moment words against the proved table
/// (`erfc.rs`).
#[derive(Clone, Copy, Debug)]
pub struct SharpPremisesV1 {
    /// Original lane words `h, rho, mu, g, gamma, k0` of the medium.
    pub parameters: [u64; 6],
    /// Upper bound of the surface shear `S = tau / mu` of the step, in 1/s.
    pub shear: u64,
    /// The pi words, checked separated from `pi` by the decimals of Lean
    /// `PiSeparated`, `pi_lo <= 3.1415926535897932` and
    /// `3.1415926535897933 <= pi_hi`, so that `pi_lo <= pi <= pi_hi`.
    /// Binary64 `pi` and its next-up meet them; an interval that merely
    /// encloses `pi` is refused unless it straddles both decimals.
    pub pi: IntervalWordsV1,
    /// `moments[k][m]` encloses `F_m(x_k) = int_0^{x_k} x^m erfc(x / 2) dx`,
    /// `x_k = k / 5`, `m = 0, 1, 2`. `F_3` cancels in `B = (H - H^T) / 2`.
    pub moments: [[IntervalWordsV1; 3]; NODES],
}

/// Dissipation split, chosen by the caller and checked:
/// `d (1 + theta) + e2 <= eps <= 1/2`.
#[derive(Clone, Copy, Debug)]
pub struct SharpSplitV1 {
    /// `d`, the derivative budget of the scalar relaxation S1.
    pub budget: u64,
    /// `theta`, the Young parameter of the strain split S1 to S2.
    pub young: u64,
    /// `e2`, the dissipation spent on the tangential port.
    pub surface: u64,
    /// `eps`, the total dissipation spent.
    pub spent: u64,
}

/// Untrusted constant words, each checked by a power inequality against the
/// pi words (or `h`). Upper bounds of the named quantities.
#[derive(Clone, Copy, Debug)]
pub struct SharpConstantsV1 {
    /// `psi >= pi^(-1/2)`: `psi^2 pi_lo >= 1`.
    pub inverse_root_pi: u64,
    /// `g0 >= (pi / 2)^(1/4)`: `2 g0^4 >= pi_hi`.
    pub g0: u64,
    /// `f0 >= (4 / (3 sqrt(pi)))^(1/2)`: `3 f0^2 >= 4 psi`.
    pub f0: u64,
    /// `aa >= 12 sqrt(3 sqrt(pi) / 8) / pi`: `aa^2 >= 54 psi^3`.
    pub aa: u64,
    /// `a2 >= 8 (sqrt 2 - 1) / (3 sqrt(pi))`: `(3 a2 + 8 psi)^2 >= 128 psi^2`.
    pub a2: u64,
    /// `s3^2 >= 3`.
    pub root_three: u64,
    /// `s15^2 >= 15`.
    pub root_fifteen: u64,
    /// `eta^2 >= h`.
    pub root_depth: u64,
}

/// Everything a cell shares with every other cell of one certificate.
#[derive(Clone, Copy, Debug)]
pub struct SharpBasisV1 {
    pub premises: SharpPremisesV1,
    pub split: SharpSplitV1,
    pub constants: SharpConstantsV1,
}

/// Untrusted rate words of one mode on one cell, in 1/s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharpRateWordsV1 {
    /// `k_J`, Lean `kJet`.
    pub jet: u64,
    /// `k_C`, Lean `kLift`.
    pub coupling: u64,
    /// `k_s`, Lean `kSurface`.
    pub surface: u64,
    /// `K`, Lean `kappa`: the cell's rate on `||x||^2 = 2 E`.
    pub rate: u64,
}

/// Untrusted words of one cell `(t0, t1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharpCellWordsV1 {
    /// Position of the cell in its history.
    pub index: usize,
    /// `t0`, in s.
    pub start: u64,
    /// `t1`, in s.
    pub end: u64,
    /// `lambda`, the finite top of the pencil, in 1/s.
    pub lambda: u64,
    /// `a1 >= alpha S delta(t1)`, in 1/s.
    pub scale: u64,
    /// `a* >= a1 sqrt(C) / 2`, `C = 1 - 2 / pi_hi`, in 1/s.
    pub norm: u64,
    /// `k`, the relaxed top after the TAIL row, in 1/s.
    pub relaxed: u64,
    /// `r`, the remote rate of Lean `remote`, in 1/s.
    pub remote: u64,
    /// `sigma >= delta(t1)^(1/2)`, in m^(1/2).
    pub root: u64,
    /// The modes of `SHARP_MODES`, in order.
    pub modes: [SharpRateWordsV1; 2],
}

/// The premise word a `Premise` refusal names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpPremise {
    Shear,
    /// Either pi word, or `pi_lo > pi_hi`.
    Pi,
}

/// The pi word a `PiSeparated` refusal names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpPiWord {
    /// `pi_lo > 3.1415926535897932`.
    Lower,
    /// `pi_hi < 3.1415926535897933`.
    Upper,
}

/// The constant a `Constant` refusal names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpConstant {
    InverseRootPi,
    G0,
    F0,
    Aa,
    A2,
    RootThree,
    RootFifteen,
    RootDepth,
}

/// The cell word a `Word` refusal names; modes are catalogue indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpWord {
    Start,
    End,
    Lambda,
    Scale,
    Norm,
    Relaxed,
    Remote,
    Root,
    Jet(usize),
    Coupling(usize),
    Surface(usize),
    Rate(usize),
}
