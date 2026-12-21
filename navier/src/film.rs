//! Deterministic integer drops on a pane, not a thin-film PDE approximation.
//!
//! The caller supplies ticks, geometry calibration and the discrete law. A
//! prepared candidate exclusively borrows its source until commit or cancellation.
//! Checkpoint digests detect drift; they are not authentication.

mod advance;
mod arrivals;
mod checkpoint;
mod coalescence;
mod pair;
mod rain;
#[cfg(test)]
mod tests;

pub use checkpoint::{Checkpoint, CheckpointError};

pub const MAX_DROPS: usize = 64;
pub const PUBLICATION_WORD_BYTES: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Tick(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seed(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wind {
    pub drift: i16,
}

/// Cell centres have coordinates `(x * pitch, y * pitch)` in 1/1024 pane thickness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pane {
    cols: u16,
    rows: u16,
    pitch: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    Capacity,
    Pane,
    Bands,
    Rain,
    CriticalVolume,
}

impl Pane {
    pub fn new(cols: u16, rows: u16, pitch: u16) -> Result<Self, ConfigError> {
        if cols == 0
            || rows == 0
            || pitch == 0
            || u32::from(cols - 1) * u32::from(pitch) > u32::from(u16::MAX)
            || u32::from(rows - 1) * u32::from(pitch) > u32::from(u16::MAX)
        {
            return Err(ConfigError::Pane);
        }
        Ok(Self { cols, rows, pitch })
    }
    pub const fn dimensions(self) -> (u16, u16) {
        (self.cols, self.rows)
    }
    pub const fn pitch(self) -> u16 {
        self.pitch
    }
}

/// Inclusive volume ceiling; contact angle is measured in thousandths of pi.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VolumeBand {
    pub max_volume_nl: u32,
    pub slide_cells_per_tick: u16,
    pub radius: u16,
    pub contact_permille: u16,
}

/// A finite counter stream; its demand never depends on a work allowance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rain {
    attempts: u8,
    chance_permille: u16,
    min_volume_nl: u32,
    max_volume_nl: u32,
}

impl Rain {
    pub fn new(
        attempts: u8,
        chance_permille: u16,
        min_volume_nl: u32,
        max_volume_nl: u32,
    ) -> Result<Self, ConfigError> {
        if usize::from(attempts) > MAX_DROPS
            || chance_permille > 1000
            || min_volume_nl == 0
            || min_volume_nl > max_volume_nl
        {
            return Err(ConfigError::Rain);
        }
        Ok(Self {
            attempts,
            chance_permille,
            min_volume_nl,
            max_volume_nl,
        })
    }
    /// Number of rain arrival attempts drawn per tick.
    pub const fn attempts(self) -> u8 {
        self.attempts
    }
    /// Arrival probability in thousandths per attempt.
    pub const fn chance_permille(self) -> u16 {
        self.chance_permille
    }
    /// Minimum drop volume (nanolitres).
    pub const fn min_volume_nl(self) -> u32 {
        self.min_volume_nl
    }
    /// Maximum drop volume (nanolitres).
    pub const fn max_volume_nl(self) -> u32 {
        self.max_volume_nl
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilmLaw {
    critical_nl: u32,
    bands: [VolumeBand; 8],
    coalesce_radius_cells: u16,
    evaporation_nl_per_tick: u32,
    rain: Rain,
}

impl FilmLaw {
    pub fn new(
        critical_nl: u32,
        bands: [VolumeBand; 8],
        coalesce_radius_cells: u16,
        evaporation_nl_per_tick: u32,
        rain: Rain,
    ) -> Result<Self, ConfigError> {
        if critical_nl == 0 {
            return Err(ConfigError::CriticalVolume);
        }
        let mut previous = 0;
        for band in bands {
            if band.max_volume_nl <= previous
                || band.radius == 0
                || !(1..1000).contains(&band.contact_permille)
            {
                return Err(ConfigError::Bands);
            }
            previous = band.max_volume_nl;
        }
        if previous != u32::MAX {
            return Err(ConfigError::Bands);
        }
        Ok(Self {
            critical_nl,
            bands,
            coalesce_radius_cells,
            evaporation_nl_per_tick,
            rain,
        })
    }
    /// Critical volume threshold (nanolitres) above which drops slide.
    pub const fn critical_nl(self) -> u32 {
        self.critical_nl
    }
    /// Ordered 8-band lookup table mapping volume to geometry and slide speed.
    pub const fn bands(self) -> [VolumeBand; 8] {
        self.bands
    }
    /// Coalescence radius measured in grid cells.
    pub const fn coalesce_radius_cells(self) -> u16 {
        self.coalesce_radius_cells
    }
    /// Per-tick evaporation volume loss (nanolitres).
    pub const fn evaporation_nl_per_tick(self) -> u32 {
        self.evaporation_nl_per_tick
    }
    /// Rain arrival distribution parameters.
    pub const fn rain(self) -> Rain {
        self.rain
    }
    fn band(self, volume: u32) -> VolumeBand {
        let mut index = 0;
        while index < self.bands.len() {
            let band = self.bands[index];
            if volume <= band.max_volume_nl {
                return band;
            }
            index += 1;
        }
        self.bands[7]
    }
}

/// Pinning is derived from volume; birth tick avoids a saturating age counter.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Drop {
    x: u16,
    y: u16,
    volume_nl: u32,
    born: Tick,
}
impl Drop {
    pub const fn cell(self) -> (u16, u16) {
        (self.x, self.y)
    }
    pub const fn volume_nl(self) -> u32 {
        self.volume_nl
    }
    pub const fn born(self) -> Tick {
        self.born
    }
    fn key(self) -> (u16, u16) {
        (self.y, self.x)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    pub arrivals: u32,
    pub merges: u32,
    pub moves: u32,
}

/// Per-attempt debits remain available on refusal, without exposing coordinates.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Work {
    pub arrivals: u32,
    pub merges: u32,
    pub moves: u32,
    pub pair_checks: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefusalReason {
    TickOrder,
    Arrivals,
    Merges,
    Moves,
    Capacity,
    VolumeOverflow,
    LedgerOverflow,
    LedgerMismatch,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub reason: RefusalReason,
    pub work: Work,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Ledger {
    arrived: u64,
    runoff: u64,
    evaporated: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct State<const N: usize> {
    drops: [Option<Drop>; N],
    tick: Option<Tick>,
    ledger: Ledger,
}
impl<const N: usize> State<N> {
    fn amount(&self) -> u64 {
        self.drops
            .iter()
            .flatten()
            .map(|d| u64::from(d.volume_nl))
            .sum()
    }
}

pub struct DropRegister<const N: usize> {
    pane: Pane,
    law: FilmLaw,
    state: State<N>,
}

/// The source cannot be observed or edited while its candidate is outstanding.
///
/// ```compile_fail
/// use navier::film::{Budget, DropRegister, Seed, Tick, Wind};
/// fn replace_during_preparation(register: &mut DropRegister<64>) {
///     let pending = register.prepare(Tick(0), Seed(0), Wind { drift: 0 },
///         Budget { arrivals: 64, merges: 63, moves: 64 }).unwrap();
///     let _snapshot = register.checkpoint();
///     DropRegister::commit(pending);
/// }
/// ```
#[must_use = "dropping the preparation cancels the tick"]
pub struct Prepared<'a, const N: usize> {
    source: &'a mut DropRegister<N>,
    candidate: State<N>,
    receipt: Receipt,
}

/// Successful ticks only. A refusal cannot be represented as a committed receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    tick: Tick,
    before_nl: u64,
    arrived_nl: u64,
    on_pane_nl: u64,
    runoff_nl: u64,
    evaporated_nl: u64,
    work: Work,
    digest: u64,
}

impl Receipt {
    pub const fn tick(self) -> Tick {
        self.tick
    }
    pub const fn before_nl(self) -> u64 {
        self.before_nl
    }
    pub const fn arrived_nl(self) -> u64 {
        self.arrived_nl
    }
    pub const fn on_pane_nl(self) -> u64 {
        self.on_pane_nl
    }
    pub const fn runoff_nl(self) -> u64 {
        self.runoff_nl
    }
    pub const fn evaporated_nl(self) -> u64 {
        self.evaporated_nl
    }
    pub const fn work(self) -> Work {
        self.work
    }
    pub const fn digest(self) -> u64 {
        self.digest
    }
}

/// Geometry words only. Use `to_bytes`, not Rust layout, at a guest boundary.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PublishedDrop {
    pub x: u16,
    pub y: u16,
    pub radius: u16,
    pub contact_permille: u16,
}
impl PublishedDrop {
    pub fn to_bytes(self) -> [u8; PUBLICATION_WORD_BYTES] {
        let mut bytes = [0; PUBLICATION_WORD_BYTES];
        for (chunk, value) in bytes.as_chunks_mut::<2>().0.iter_mut().zip([
            self.x,
            self.y,
            self.radius,
            self.contact_permille,
        ]) {
            chunk.copy_from_slice(&value.to_le_bytes());
        }
        bytes
    }
}

impl<const N: usize> DropRegister<N> {
    pub fn new(pane: Pane, law: FilmLaw) -> Result<Self, ConfigError> {
        if N == 0 || N > MAX_DROPS {
            return Err(ConfigError::Capacity);
        }
        Ok(Self {
            pane,
            law,
            state: State {
                drops: [None; N],
                tick: None,
                ledger: Ledger::default(),
            },
        })
    }
    pub const fn last_tick(&self) -> Option<Tick> {
        self.state.tick
    }
    pub fn on_pane_nl(&self) -> u64 {
        self.state.amount()
    }

    /// Version-one counter hash. No PRNG state, probability claim or budget input.
    pub fn rain(&self, seed: Seed, tick: Tick, index: u32) -> Option<Drop> {
        rain::generate(self.pane, self.law.rain, seed, tick, index)
    }

    /// First tick is arbitrary; subsequent ticks must be consecutive. Gaps refuse.
    pub fn prepare(
        &mut self,
        tick: Tick,
        seed: Seed,
        wind: Wind,
        budget: Budget,
    ) -> Result<Prepared<'_, N>, Refusal> {
        let mut work = Work::default();
        let refuse = |reason, work| Refusal { reason, work };
        if self
            .state
            .tick
            .is_some_and(|last| last.0.checked_add(1) != Some(tick.0))
        {
            return Err(refuse(RefusalReason::TickOrder, work));
        }
        let before_nl = self.state.amount();
        let mut candidate = self.state;
        let advanced = advance::evaluate(candidate.drops, self.pane, self.law, wind, budget.moves)?;
        candidate.drops = advanced.drops;
        work = advanced.work;
        let runoff_nl = advanced.runoff_nl;
        let evaporated_nl = advanced.evaporated_nl;
        let arrived = arrivals::evaluate(
            candidate.drops,
            self,
            seed,
            tick,
            budget.arrivals,
            work.moves,
        )?;
        candidate.drops = arrived.drops;
        work = arrived.work;
        let arrived_nl = arrived.arrived_nl;
        sort(&mut candidate.drops);
        let (drops, charged) = coalescence::evaluate(
            candidate.drops,
            self.law.coalesce_radius_cells,
            budget.merges,
            work.arrivals,
            work.moves,
        )?;
        candidate.drops = drops;
        work = charged;
        sort(&mut candidate.drops);
        candidate.tick = Some(tick);
        let on_pane_nl = candidate.amount();
        if before_nl + arrived_nl != on_pane_nl + runoff_nl + evaporated_nl {
            return Err(refuse(RefusalReason::LedgerMismatch, work));
        }
        candidate.ledger.arrived = candidate
            .ledger
            .arrived
            .checked_add(arrived_nl)
            .ok_or_else(|| refuse(RefusalReason::LedgerOverflow, work))?;
        candidate.ledger.runoff = candidate
            .ledger
            .runoff
            .checked_add(runoff_nl)
            .ok_or_else(|| refuse(RefusalReason::LedgerOverflow, work))?;
        candidate.ledger.evaporated = candidate
            .ledger
            .evaporated
            .checked_add(evaporated_nl)
            .ok_or_else(|| refuse(RefusalReason::LedgerOverflow, work))?;
        let mut receipt = Receipt {
            tick,
            before_nl,
            arrived_nl,
            on_pane_nl,
            runoff_nl,
            evaporated_nl,
            work,
            digest: 0,
        };
        receipt.digest = checkpoint::receipt_digest(self.pane, self.law, &candidate, &receipt);
        Ok(Prepared {
            source: self,
            candidate,
            receipt,
        })
    }

    /// Installs exactly the exclusively prepared candidate; no replacement argument.
    pub fn commit(prepared: Prepared<'_, N>) -> Receipt {
        prepared.source.state = prepared.candidate;
        prepared.receipt
    }

    /// Strict `(y, x, radius)` order follows from unique, sorted cell centres.
    pub fn published(&self) -> impl ExactSizeIterator<Item = PublishedDrop> + '_ {
        let count = self.state.drops.iter().take_while(|d| d.is_some()).count();
        self.state.drops[..count].iter().map(|slot| {
            let drop = slot.expect("canonical live prefix");
            let band = self.law.band(drop.volume_nl);
            PublishedDrop {
                x: drop.x * self.pane.pitch,
                y: drop.y * self.pane.pitch,
                radius: band.radius,
                contact_permille: band.contact_permille,
            }
        })
    }
}

#[allow(clippy::manual_abs_diff)] // Keep ordered subtraction in checked scalar lowering.
fn near(a: Drop, b: Drop, radius: u16) -> bool {
    let x = u64::from(if a.x >= b.x { a.x - b.x } else { b.x - a.x });
    let y = u64::from(if a.y >= b.y { a.y - b.y } else { b.y - a.y });
    x * x + y * y <= u64::from(radius) * u64::from(radius)
}

// Fixed insertion order avoids allocator use and implementation-dependent tie rules.
fn sort<const N: usize>(drops: &mut [Option<Drop>; N]) {
    for i in 1..N {
        let mut j = i;
        while j > 0 && before(drops[j], drops[j - 1]) {
            drops.swap(j - 1, j);
            j -= 1;
        }
    }
}

fn before(left: Option<Drop>, right: Option<Drop>) -> bool {
    match (left, right) {
        (Some(a), Some(b)) => {
            if a.y != b.y {
                a.y < b.y
            } else if a.x != b.x {
                a.x < b.x
            } else if a.volume_nl != b.volume_nl {
                a.volume_nl < b.volume_nl
            } else {
                a.born.0 < b.born.0
            }
        }
        (Some(_), None) => true,
        _ => false,
    }
}
