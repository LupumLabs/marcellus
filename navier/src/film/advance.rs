use super::{Drop, FilmLaw, Pane, Refusal, RefusalReason, Wind, Work};

pub(super) struct Advanced<const N: usize> {
    pub(super) drops: [Option<Drop>; N],
    pub(super) runoff_nl: u64,
    pub(super) evaporated_nl: u64,
    pub(super) work: Work,
}

struct AdvancedDrop {
    drop: Option<Drop>,
    runoff_nl: u32,
    evaporated_nl: u32,
    work: Work,
}

fn advance_drop(
    mut drop: Drop,
    pane: Pane,
    law: FilmLaw,
    wind: Wind,
    move_allowance: u32,
    mut work: Work,
) -> Result<AdvancedDrop, Refusal> {
    let loss = drop.volume_nl.min(law.evaporation_nl_per_tick);
    drop.volume_nl -= loss;
    let mut runoff_nl = 0;
    let next_slot = if drop.volume_nl == 0 {
        None
    } else if drop.volume_nl >= law.critical_nl {
        let speed = law.band(drop.volume_nl).slide_cells_per_tick;
        if speed != 0 || wind.drift != 0 {
            if work.moves == move_allowance {
                return Err(Refusal {
                    reason: RefusalReason::Moves,
                    work,
                });
            }
            work.moves += 1;
            let x = drop.x as i32 + i32::from(wind.drift);
            let y = u32::from(drop.y) + u32::from(speed);
            if x < 0 || x >= pane.cols as i32 || y >= u32::from(pane.rows) {
                runoff_nl = drop.volume_nl;
                None
            } else {
                drop.x = x as u16;
                drop.y = y as u16;
                Some(drop)
            }
        } else {
            Some(drop)
        }
    } else {
        Some(drop)
    };
    Ok(AdvancedDrop {
        drop: next_slot,
        runoff_nl,
        evaporated_nl: loss,
        work,
    })
}

pub(super) fn evaluate<const N: usize>(
    mut drops: [Option<Drop>; N],
    pane: Pane,
    law: FilmLaw,
    wind: Wind,
    move_allowance: u32,
) -> Result<Advanced<N>, Refusal> {
    let mut work = Work::default();
    let mut runoff_nl = 0;
    let mut evaporated_nl = 0;
    let mut index = 0;
    while index < N {
        let slot = drops[index];
        if let Some(drop) = slot {
            let advanced = advance_drop(drop, pane, law, wind, move_allowance, work)?;
            evaporated_nl += u64::from(advanced.evaporated_nl);
            runoff_nl += u64::from(advanced.runoff_nl);
            drops[index] = advanced.drop;
            work = advanced.work;
        }
        index += 1;
    }
    Ok(Advanced {
        drops,
        runoff_nl,
        evaporated_nl,
        work,
    })
}
