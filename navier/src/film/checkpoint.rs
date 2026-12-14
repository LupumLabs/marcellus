use super::*;

pub const MAX_CHECKPOINT_BYTES: usize = 1182;
const MAGIC: &[u8; 8] = b"NVFILM01";

/// Opaque, bounded wire bytes. Restore validates their full content and checksum.
#[derive(Clone, PartialEq, Eq)]
pub struct Checkpoint {
    bytes: [u8; MAX_CHECKPOINT_BYTES],
    len: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckpointError {
    Length,
    Version,
    Checksum,
    Capacity,
    Configuration(ConfigError),
    State,
    Ledger,
}

impl Checkpoint {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        if bytes.len() < 16 || bytes.len() > MAX_CHECKPOINT_BYTES {
            return Err(CheckpointError::Length);
        }
        let mut result = Self {
            bytes: [0; MAX_CHECKPOINT_BYTES],
            len: bytes.len(),
        };
        result.bytes[..bytes.len()].copy_from_slice(bytes);
        Ok(result)
    }
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

pub(super) struct Hash(u64);
impl Hash {
    pub(super) const fn new() -> Self {
        Self(0xcbf29ce484222325)
    }
    pub(super) fn bytes(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x100000001b3);
        }
    }
    pub(super) const fn finish(self) -> u64 {
        self.0
    }
}

struct Writer(Checkpoint);
impl Writer {
    fn new() -> Self {
        Self(Checkpoint {
            bytes: [0; MAX_CHECKPOINT_BYTES],
            len: 0,
        })
    }
    fn bytes(&mut self, bytes: &[u8]) {
        let start = self.0.len;
        self.0.bytes[start..start + bytes.len()].copy_from_slice(bytes);
        self.0.len += bytes.len();
    }
    fn u8(&mut self, value: u8) {
        self.bytes(&[value]);
    }
    fn u16(&mut self, value: u16) {
        self.bytes(&value.to_le_bytes());
    }
    fn u32(&mut self, value: u32) {
        self.bytes(&value.to_le_bytes());
    }
    fn u64(&mut self, value: u64) {
        self.bytes(&value.to_le_bytes());
    }
}
struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn bytes<const M: usize>(&mut self) -> Result<[u8; M], CheckpointError> {
        let (value, tail) = self.0.split_at_checked(M).ok_or(CheckpointError::Length)?;
        self.0 = tail;
        value.try_into().map_err(|_| CheckpointError::Length)
    }
    fn u8(&mut self) -> Result<u8, CheckpointError> {
        Ok(self.bytes::<1>()?[0])
    }
    fn u16(&mut self) -> Result<u16, CheckpointError> {
        Ok(u16::from_le_bytes(self.bytes()?))
    }
    fn u32(&mut self) -> Result<u32, CheckpointError> {
        Ok(u32::from_le_bytes(self.bytes()?))
    }
    fn u64(&mut self) -> Result<u64, CheckpointError> {
        Ok(u64::from_le_bytes(self.bytes()?))
    }
}

fn encode<const N: usize>(pane: Pane, law: FilmLaw, state: &State<N>) -> Checkpoint {
    let mut w = Writer::new();
    w.bytes(MAGIC);
    w.u8(N as u8);
    w.u16(pane.cols);
    w.u16(pane.rows);
    w.u16(pane.pitch);
    w.u32(law.critical_nl);
    for band in law.bands {
        w.u32(band.max_volume_nl);
        w.u16(band.slide_cells_per_tick);
        w.u16(band.radius);
        w.u16(band.contact_permille);
    }
    w.u16(law.coalesce_radius_cells);
    w.u32(law.evaporation_nl_per_tick);
    w.u8(law.rain.attempts);
    w.u16(law.rain.chance_permille);
    w.u32(law.rain.min_volume_nl);
    w.u32(law.rain.max_volume_nl);
    w.u8(u8::from(state.tick.is_some()));
    w.u64(state.tick.map_or(0, |tick| tick.0));
    w.u64(state.ledger.arrived);
    w.u64(state.ledger.runoff);
    w.u64(state.ledger.evaporated);
    w.u8(state.drops.iter().flatten().count() as u8);
    for drop in state.drops.iter().flatten() {
        w.u16(drop.x);
        w.u16(drop.y);
        w.u32(drop.volume_nl);
        w.u64(drop.born.0);
    }
    let mut hash = Hash::new();
    hash.bytes(w.0.as_bytes());
    w.u64(hash.finish());
    w.0
}

impl<const N: usize> DropRegister<N> {
    pub fn checkpoint(&self) -> Checkpoint {
        encode(self.pane, self.law, &self.state)
    }

    /// Rejects noncanonical or out-of-domain state, even with a matching checksum.
    pub fn restore(checkpoint: &Checkpoint) -> Result<Self, CheckpointError> {
        let bytes = checkpoint.as_bytes();
        let (body, checksum) = bytes.split_at(bytes.len() - 8);
        let mut hash = Hash::new();
        hash.bytes(body);
        if hash.finish().to_le_bytes() != checksum {
            return Err(CheckpointError::Checksum);
        }
        let mut r = Reader(body);
        if &r.bytes::<8>()? != MAGIC {
            return Err(CheckpointError::Version);
        }
        if usize::from(r.u8()?) != N || N == 0 || N > MAX_DROPS {
            return Err(CheckpointError::Capacity);
        }
        let pane =
            Pane::new(r.u16()?, r.u16()?, r.u16()?).map_err(CheckpointError::Configuration)?;
        let critical = r.u32()?;
        let mut bands = [VolumeBand {
            max_volume_nl: 0,
            slide_cells_per_tick: 0,
            radius: 0,
            contact_permille: 0,
        }; 8];
        for band in &mut bands {
            *band = VolumeBand {
                max_volume_nl: r.u32()?,
                slide_cells_per_tick: r.u16()?,
                radius: r.u16()?,
                contact_permille: r.u16()?,
            };
        }
        let radius = r.u16()?;
        let evaporation = r.u32()?;
        let rain = Rain::new(r.u8()?, r.u16()?, r.u32()?, r.u32()?)
            .map_err(CheckpointError::Configuration)?;
        let law = FilmLaw::new(critical, bands, radius, evaporation, rain)
            .map_err(CheckpointError::Configuration)?;
        let mut register = Self::new(pane, law).map_err(CheckpointError::Configuration)?;
        let tag = r.u8()?;
        let tick = r.u64()?;
        register.state.tick = match (tag, tick) {
            (0, 0) => None,
            (1, value) => Some(Tick(value)),
            _ => return Err(CheckpointError::State),
        };
        register.state.ledger = Ledger {
            arrived: r.u64()?,
            runoff: r.u64()?,
            evaporated: r.u64()?,
        };
        let count = usize::from(r.u8()?);
        if count > N {
            return Err(CheckpointError::Capacity);
        }
        for i in 0..count {
            let drop = Drop {
                x: r.u16()?,
                y: r.u16()?,
                volume_nl: r.u32()?,
                born: Tick(r.u64()?),
            };
            if drop.x >= pane.cols
                || drop.y >= pane.rows
                || drop.volume_nl == 0
                || register.state.tick.is_none_or(|tick| drop.born > tick)
            {
                return Err(CheckpointError::State);
            }
            for prior in register.state.drops[..i].iter().flatten() {
                if prior.key() >= drop.key() || near(*prior, drop, law.coalesce_radius_cells) {
                    return Err(CheckpointError::State);
                }
            }
            register.state.drops[i] = Some(drop);
        }
        if !r.0.is_empty() {
            return Err(CheckpointError::Length);
        }
        let ledger = register.state.ledger;
        if register
            .state
            .amount()
            .checked_add(ledger.runoff)
            .and_then(|x| x.checked_add(ledger.evaporated))
            != Some(ledger.arrived)
        {
            return Err(CheckpointError::Ledger);
        }
        if register.state.tick.is_none() && ledger != Ledger::default() {
            return Err(CheckpointError::State);
        }
        Ok(register)
    }
}

impl Receipt {
    pub fn to_bytes(self) -> [u8; 72] {
        let mut bytes = [0; 72];
        for (chunk, value) in bytes[..48].as_chunks_mut::<8>().0.iter_mut().zip([
            self.tick.0,
            self.before_nl,
            self.arrived_nl,
            self.on_pane_nl,
            self.runoff_nl,
            self.evaporated_nl,
        ]) {
            chunk.copy_from_slice(&value.to_le_bytes());
        }
        for (chunk, value) in bytes[48..64].as_chunks_mut::<4>().0.iter_mut().zip([
            self.work.arrivals,
            self.work.merges,
            self.work.moves,
            self.work.pair_checks,
        ]) {
            chunk.copy_from_slice(&value.to_le_bytes());
        }
        bytes[64..].copy_from_slice(&self.digest.to_le_bytes());
        bytes
    }
}

pub(super) fn receipt_digest<const N: usize>(
    pane: Pane,
    law: FilmLaw,
    state: &State<N>,
    receipt: &Receipt,
) -> u64 {
    let mut hash = Hash::new();
    hash.bytes(b"NVRECP01");
    hash.bytes(encode(pane, law, state).as_bytes());
    hash.bytes(&receipt.to_bytes()[..64]);
    hash.finish()
}
