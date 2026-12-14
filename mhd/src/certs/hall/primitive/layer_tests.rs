use super::*;
use proptest::prelude::*;

fn exact(x: u64) -> Band {
    Band { lower: x, upper: x }
}

#[test]
fn domain_rejects_unknown_or_ambiguous_geometry() {
    let bins = [exact(1), exact(4)];
    assert_eq!(
        ReciprocalProfile::new(0, &bins).unwrap_err(),
        ProfileError::ZeroScale
    );
    assert_eq!(
        ReciprocalProfile::new(1, &[]).unwrap_err(),
        ProfileError::BinCount(0)
    );
    assert_eq!(
        ReciprocalProfile::new(1, &vec![bins[0]; 65536]).unwrap_err(),
        ProfileError::BinCount(65536)
    );
    for invalid in [exact(0), Band { lower: 2, upper: 1 }] {
        assert_eq!(
            ReciprocalProfile::new(1, &[bins[0], invalid]).unwrap_err(),
            ProfileError::Band(1)
        );
    }
    let p = ReciprocalProfile::new(1, &bins).unwrap();
    assert_eq!(p.on_grid(2, 1, 0).unwrap_err(), ProfileError::Extent(2));
    assert_eq!(p.on_grid(3, 0, 0).unwrap_err(), ProfileError::ZeroPeriods);
    assert_eq!(
        p.on_grid(3, 1, 6).unwrap_err(),
        ProfileError::Phase { tick: 6, period: 6 }
    );
    assert_eq!(
        p.on_grid(3, 1, 5).unwrap().link(3),
        Err(ProfileError::Center(3))
    );
}

#[test]
fn constructor_preserves_error_priority_and_allocation_failure() {
    let invalid = vec![exact(0); 65536];
    assert_eq!(
        ReciprocalProfile::new(0, &invalid).unwrap_err(),
        ProfileError::ZeroScale
    );
    assert_eq!(
        ReciprocalProfile::new(1, &invalid).unwrap_err(),
        ProfileError::BinCount(invalid.len())
    );
    assert_eq!(
        ReciprocalProfile::new(1, &invalid[..2]).unwrap_err(),
        ProfileError::Band(0)
    );
    // Force capacity overflow without asking the allocator for memory.
    assert_eq!(reserve(usize::MAX).unwrap_err(), ProfileError::Allocation);
}

#[test]
fn both_columns_keep_the_exclusive_prefix_and_final_sum() {
    let bands = [
        Band { lower: 1, upper: 2 },
        Band {
            lower: 3,
            upper: u64::MAX,
        },
        Band { lower: 4, upper: 7 },
    ];
    let profile = ReciprocalProfile::new(5, &bands).unwrap();
    let low = construction::column(&profile.lower);
    let high = construction::column(&profile.upper);
    assert_eq!(low.bins.len(), bands.len());
    assert_eq!(high.bins.len(), bands.len());
    let mut sums = (0_u128, 0_u128);
    for (i, band) in bands.iter().enumerate() {
        assert_eq!((low.bins[i].before, high.bins[i].before), sums);
        assert_eq!(
            (low.bins[i].height, high.bins[i].height),
            (band.lower, band.upper)
        );
        sums.0 += u128::from(band.lower);
        sums.1 += u128::from(band.upper);
    }
    assert_eq!((low.sum, high.sum), sums);
}

#[test]
fn one_tick_can_move_either_endpoint_across_a_jump() {
    let profile = ReciprocalProfile::new(8, &[exact(8), exact(2)]).unwrap();
    let aligned = profile.on_grid(4, 1, 0).unwrap();
    let shifted = profile.on_grid(4, 1, 1).unwrap();
    assert_eq!(aligned.link(0), Ok(exact(5)));
    assert_eq!(aligned.link(1), Ok(exact(8)));
    assert_eq!(aligned.link(3), Ok(exact(2)));
    assert_eq!(shifted.link(1), Ok(Band { lower: 6, upper: 7 }));
    assert_eq!(shifted.link(3), Ok(Band { lower: 3, upper: 4 }));
}

#[test]
fn extreme_phase_and_period_counts_keep_the_partial_bin() {
    let n = u32::MAX as usize;
    let bins = usize::from(u16::MAX);
    let mut heights = vec![exact(u64::MAX); bins];
    let phase = n as u64 * bins as u64 - 1;
    let p = ReciprocalProfile::new(1, &heights).unwrap();
    assert_eq!(
        p.on_grid(n, u32::MAX, phase).unwrap().link(n - 1),
        Ok(exact(u64::MAX))
    );
    // One tick before the seam, a link spans the last tick plus the first
    // 2*C-1 ticks. A binary64 phase product loses the last tick.
    heights[0] = exact(1);
    let p = ReciprocalProfile::new(1, &heights).unwrap();
    let num = u128::from(u64::MAX) + 2 * bins as u128 - 1;
    let den = 2 * bins as u128;
    assert_eq!(
        p.on_grid(n, 1, phase).unwrap().link(1),
        Ok(Band {
            lower: (num / den) as u64,
            upper: num.div_ceil(den) as u64
        })
    );
}

// Direct unwrapped tick integration. No primitive or phase reduction at the endpoints.
fn direct(bins: &[Band], n: usize, periods: u32, phase: u64, j: usize) -> Band {
    let c = bins.len();
    let width = 2 * periods as usize * c;
    let first = (j + n - 1) * periods as usize * c + phase as usize;
    let mut lo = 0_u128;
    let mut hi = 0_u128;
    for i in first..first + width {
        let b = bins[i / n % c];
        lo += u128::from(b.lower);
        hi += u128::from(b.upper);
    }
    Band {
        lower: (lo / width as u128) as u64,
        upper: hi.div_ceil(width as u128) as u64,
    }
}

proptest! {
    #[test]
    fn every_link_encloses_the_unwrapped_tick_integral(
        pairs in prop::collection::vec((1..=u64::MAX, 1..=u64::MAX), 1..14),
        n in 3_usize..36, m in 1_u32..35, origin in any::<u64>()
    ) {
        let bins: Vec<_> = pairs.into_iter().map(|(a, b)| Band { lower: a.min(b), upper: a.max(b) }).collect();
        let phase = origin % (n * bins.len()) as u64;
        let p = ReciprocalProfile::new(17, &bins).unwrap();
        let sampling = p.on_grid(n, m, phase).unwrap();
        for j in 0..n {
            prop_assert_eq!(sampling.link(j), Ok(direct(&bins, n, m, phase, j)));
        }
    }
}
