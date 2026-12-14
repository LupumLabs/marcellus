//! Prescribed-traction surface models and bounded geometry queries.
//!
//! The `surface` feature exposes this module, including the fixed-profile
//! [`Producer`], the owned finite-slab [`response::Producer`] and [`geometry`].
//! The default `simulation` feature includes both `surface` and `tube`.
//!
//! [`response::Producer::prepare`] takes an affine [`response::StepRequest`] on a
//! linear viscous reference slab with three horizontal waves. Duration is in
//! seconds and normal and shear loads are in pascals. The producer owns the
//! operator and the committed coefficients, time and step count. A prepared step
//! exclusively borrows that state. Commit installs the candidate and returns a
//! copied endpoint [`response::Snapshot`] with height phases in metres. A
//! preparation refusal, dropping the guard, or [`response::PreparedStep::cancel`]
//! preserves the committed endpoint and retains work already charged. Commit
//! remains available if the preparation's cancellation token is later cancelled.
//! Numerical diagnostics measure the finite response.
//!
//! With `tube`, `response::ResponseTube` derives exact rational error bounds
//! from response receipt words for the prescribed linear continuum slab,
//! conditional on the initial, model and regularity premises and the written
//! energy derivation. Pressure and normal-stress bounds from the rate channel
//! also need a compatible start and bitwise matching load words at cell joins.
//! Host scheduling and physical inputs remain caller responsibilities.
//!
//! # Fixed packet profile
//!
//! This two-chart profile uses announced affine normal traction packets.
//! [`Producer::prepare`] checks the packet and borrows the owner until commit
//! or cancellation. Commit returns an owned [`CellReceipt`]. Packet refusal or
//! a dropped proposal preserves the committed cell, sequence and ledger, with
//! any charged attempt retained.
//!
//! Stored words and ledger quantities have exact integer meanings. They are not
//! physical certificates until the all-test continuum bridge is established.
//! Physical initial preparation, source commitment, tick accuracy and scheduling
//! remain caller obligations. No method authenticates an initial energy ball.
//!
//! The profile is the longitudinal pair +/-(1,0), both real phases, zero
//! represented tangential load, parameter ratios in [199/200,201/200], and a
//! 1/32-second cell. Force amplitude is at most 23/8192 and slew at most 1/4096.
//! A zero-padded 513-cell block charges whole cells to cover 16-second windows.
//! Reconstructions are right-continuous; events occur at cell starts, including
//! a right-endpoint event in an observation window (t-16,t].
//!
//! Each next-cell packet must be acknowledged before the physical source uses
//! it. The wire format is little endian: bytes 0..8 are `RQ103P01`, 8..10 the
//! u16 sequence, byte 10 the affine piece code 1, byte 11 the swap flag 0 or 1,
//! bytes 12..44 four signed Q44 i64 words (start x,y then end x,y), and bytes
//! 44..128 zero. Sequence wrap assumes one outstanding packet and bounded delay.

pub mod camera;
mod commit;
pub mod complete_work;
mod evolution;
mod ledger;
pub mod observation;
mod packet;
pub mod phase;
mod profile;
pub mod residual;
#[cfg_attr(
    feature = "tube",
    doc = "The `tube` feature also exposes [`ResponseTube`](response::ResponseTube)."
)]
pub mod response;
#[cfg(test)]
mod tests;
pub mod traction_cap;

pub const PACKET_BYTES: usize = 128;
pub const WINDOW_CELLS: usize = 513;

/// The only stored physical shapes. Powers zero and one are structural zeros.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Chart {
    Cubic,
    Quintic,
}

/// Two signed two's-complement integers, each divided by 2^44.
///
/// Constructing a phase preserves its words; it does not admit their magnitude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q44Phase {
    words: [u64; 2],
}

impl Q44Phase {
    pub const ZERO: Self = Self { words: [0; 2] };

    pub const fn from_words(words: [u64; 2]) -> Self {
        Self { words }
    }

    pub const fn words(self) -> [u64; 2] {
        self.words
    }
}

/// Five exact positive rational parameters, ordered h, rho, mu, g, gamma.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters24 {
    ratios: [[u32; 2]; 5],
    kappa_numerator: u128,
    kappa_denominator: u128,
}

/// Untrusted numeric initial core. No tail estimate or preparation is inferred.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitialCore {
    chart: Chart,
    eta: Q44Phase,
    force: Q44Phase,
}

impl InitialCore {
    pub const fn new(chart: Chart, eta: Q44Phase, force: Q44Phase) -> Self {
        Self { chart, eta, force }
    }

    pub const fn chart(self) -> Chart {
        self.chart
    }

    pub const fn eta(self) -> Q44Phase {
        self.eta
    }

    pub const fn force(self) -> Q44Phase {
        self.force
    }
}

/// Typed refusal of this exact fixed profile, without a claim of physical excess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Parameter,
    PacketSize,
    Header,
    Sequence,
    Reserved,
    EventEncoding,
    Continuity,
    Amplitude,
    Slew,
    InitialRange,
    Invariant,
    EventLimit,
    LedgerLimit,
    Arithmetic,
    Work,
}

/// Credits for complete bounded update attempts, independent of elapsed time.
///
/// One credit is charged before parsing and is never refunded. This is an
/// attempt count, not a limb-operation count or a wall-clock deadline claim.
#[derive(Debug, PartialEq, Eq)]
pub struct UpdateBudget {
    remaining: u32,
}

impl UpdateBudget {
    pub const fn new(attempts: u32) -> Self {
        Self {
            remaining: attempts,
        }
    }

    pub const fn remaining(&self) -> u32 {
        self.remaining
    }

    fn charge(&mut self) -> Result<(), Error> {
        if self.remaining == 0 {
            return Err(Error::Work);
        }
        self.remaining -= 1;
        Ok(())
    }
}

/// Exact fixed-profile cell quantities; no independent physical validity claim.
///
/// F/R are Q80 squared temporal L2 quantities. K/D are Q64 additive quantities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellCharge {
    forcing_squared: u128,
    residual_squared: u128,
    kinematic: u64,
    jump: u64,
    events: u8,
}

impl CellCharge {
    pub const fn forcing_squared_q80(self) -> u128 {
        self.forcing_squared
    }

    pub const fn residual_squared_q80(self) -> u128 {
        self.residual_squared
    }

    pub const fn kinematic_q64(self) -> u64 {
        self.kinematic
    }

    pub const fn jump_q64(self) -> u64 {
        self.jump
    }

    pub const fn events(self) -> u8 {
        self.events
    }
}

/// Exact sums for the current zero-padded 513-cell block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LedgerTotals {
    forcing_squared: u128,
    residual_squared: u128,
    kinematic: u128,
    jump: u128,
    events: u8,
}

impl LedgerTotals {
    pub const fn forcing_squared_q80(self) -> u128 {
        self.forcing_squared
    }

    pub const fn residual_squared_q80(self) -> u128 {
        self.residual_squared
    }

    pub const fn kinematic_q64(self) -> u128 {
        self.kinematic
    }

    pub const fn jump_q64(self) -> u128 {
        self.jump
    }

    pub const fn events(self) -> u8 {
        self.events
    }
}

/// Actual stored affine cell, with both endpoints and immutable parameter bytes.
///
/// On local time s in [0,1/32], eta and force interpolate these endpoints.
/// q=force-kappa*eta and w=psi_chart*q; horizontal velocity is the compatible
/// vertical derivative. The old chart identifies a possible left-limit jump.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellReconstruction {
    parameters: Parameters24,
    origin: InitialCore,
    eta_start: Q44Phase,
    eta_end: Q44Phase,
    force_start: Q44Phase,
    force_end: Q44Phase,
    old_chart: Chart,
    chart: Chart,
    sequence: u16,
}

impl CellReconstruction {
    pub const fn parameters(&self) -> &Parameters24 {
        &self.parameters
    }

    /// Original numeric core, preserved across every update and chart swap.
    pub const fn origin(&self) -> InitialCore {
        self.origin
    }

    pub const fn eta_start(&self) -> Q44Phase {
        self.eta_start
    }

    pub const fn eta_end(&self) -> Q44Phase {
        self.eta_end
    }

    pub const fn force_start(&self) -> Q44Phase {
        self.force_start
    }

    pub const fn force_end(&self) -> Q44Phase {
        self.force_end
    }

    pub const fn old_chart(&self) -> Chart {
        self.old_chart
    }

    pub const fn chart(&self) -> Chart {
        self.chart
    }

    pub const fn sequence(&self) -> u16 {
        self.sequence
    }
}

/// Owned input-bound receipt of the actual installed fixed-profile cell.
///
/// Retaining arbitrarily many receipts is consumer storage, not producer state.
/// This receipt neither attests physical preparation nor grants a continuum or
/// downstream exposure certificate before the separate bridges are proved.
#[derive(Debug, PartialEq, Eq)]
pub struct CellReceipt {
    reconstruction: CellReconstruction,
    charge: CellCharge,
    totals: LedgerTotals,
}

impl CellReceipt {
    pub const fn reconstruction(&self) -> &CellReconstruction {
        &self.reconstruction
    }

    pub const fn charge(&self) -> CellCharge {
        self.charge
    }

    pub const fn totals(&self) -> LedgerTotals {
        self.totals
    }
}

/// Fixed-storage producer for the affine piece packet profile.
///
/// [`Producer::new`] performs bounded setup. [`Producer::prepare`] charges an
/// attempt and checks the next packet before issuing an installation capability.
///
/// The original numeric core is retained unchanged. Interpreting it as a center
/// within full-X distance E0=3/10000 of an original physical state is a separate
/// preparation premise, never established by accepting a caller-supplied number.
#[derive(Debug)]
pub struct Producer {
    parameters: Parameters24,
    origin: InitialCore,
    current: InitialCore,
    ledger: ledger::Ledger,
    sequence: u16,
}

impl Producer {
    pub const fn parameters(&self) -> &Parameters24 {
        &self.parameters
    }

    pub const fn origin(&self) -> InitialCore {
        self.origin
    }

    pub const fn current(&self) -> InitialCore {
        self.current
    }

    pub const fn sequence(&self) -> u16 {
        self.sequence
    }

    pub const fn totals(&self) -> LedgerTotals {
        self.ledger.totals
    }
}

/// Exclusive authority to install one identical prospective cell.
///
/// No ring copy is retained. Dropping or cancelling preserves committed state
/// and leaves the independent attempt debit spent. There is no custom Drop.
#[derive(Debug)]
#[must_use = "commit installs the checked cell; dropping or cancelling preserves state"]
pub struct PreparedCell<'s> {
    state: &'s mut Producer,
    reconstruction: CellReconstruction,
    charge: CellCharge,
    totals: LedgerTotals,
}

pub mod geometry;
