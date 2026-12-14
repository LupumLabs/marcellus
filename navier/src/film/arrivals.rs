use super::{Drop, DropRegister, Refusal, RefusalReason, Seed, Tick, Work};

pub(super) struct Arrived<const N: usize> {
    pub(super) drops: [Option<Drop>; N],
    pub(super) arrived_nl: u64,
    pub(super) work: Work,
}

struct Admission {
    slot: usize,
    work: Work,
}

fn admit<const N: usize>(
    drops: &[Option<Drop>; N],
    arrival_allowance: u32,
    mut work: Work,
) -> Result<Admission, Refusal> {
    if work.arrivals == arrival_allowance {
        return Err(Refusal {
            reason: RefusalReason::Arrivals,
            work,
        });
    }
    work.arrivals += 1;
    let mut slot = 0;
    while slot < N && drops[slot].is_some() {
        slot += 1;
    }
    if slot == N {
        return Err(Refusal {
            reason: RefusalReason::Capacity,
            work,
        });
    }
    Ok(Admission { slot, work })
}

pub(super) fn evaluate<const N: usize>(
    mut drops: [Option<Drop>; N],
    source: &DropRegister<N>,
    seed: Seed,
    tick: Tick,
    arrival_allowance: u32,
    moves: u32,
) -> Result<Arrived<N>, Refusal> {
    let mut work = Work {
        moves,
        ..Work::default()
    };
    let mut arrived_nl = 0;
    let mut index = 0;
    while index < u32::from(source.law.rain.attempts) {
        if let Some(drop) = source.rain(seed, tick, index) {
            let admitted = admit(&drops, arrival_allowance, work)?;
            drops[admitted.slot] = Some(drop);
            arrived_nl += u64::from(drop.volume_nl);
            work = admitted.work;
        }
        index += 1;
    }
    Ok(Arrived {
        drops,
        arrived_nl,
        work,
    })
}
