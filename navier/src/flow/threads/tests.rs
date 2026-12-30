use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    sync::Condvar,
    time::Duration,
};

use super::*;

#[test]
fn every_part_is_done_once() {
    for hands in [1, 2, 7, 40] {
        let mut done = vec![0; hands];
        let mut parts = [0; 23];
        share(&mut done, parts.iter_mut(), |done, part| {
            *part += 1;
            *done += 1;
        });
        assert_eq!(parts, [1; 23]);
        assert_eq!(done.iter().sum::<i32>(), 23);
    }
}

/// Each part waits for the others, which come only if three threads work.
#[test]
fn parts_are_done_at_the_same_time() {
    let (met, gave_up) = (Mutex::new((0, false)), Condvar::new());
    share(&mut [(); 3], 0..3, |(), _| {
        let mut state = met.lock().unwrap();
        state.0 += 1;
        gave_up.notify_all();
        let missing = |&mut (here, late): &mut (i32, bool)| here < 3 && !late;
        let wait = gave_up.wait_timeout_while(state, Duration::from_secs(60), missing);
        let (mut state, waited) = wait.unwrap();
        state.1 |= waited.timed_out();
        gave_up.notify_all();
    });
    assert_eq!(met.into_inner().unwrap(), (3, false));
}

#[test]
fn the_threads_that_start_do_all_the_parts() {
    for starting in 0..4 {
        let (mut done, mut parts, mut started) = ([0; 4], [0; 23], 0);
        let builder = || {
            started += 1;
            let refused = || io::Error::from(io::ErrorKind::WouldBlock);
            (started <= starting).then(Builder::new).ok_or_else(refused)
        };
        let work = |done: &mut usize, part: &mut i32| {
            *part += 1;
            *done += 1;
        };
        share_on(&mut done, parts.iter_mut(), work, builder);
        assert_eq!(parts, [1; 23]);
        assert_eq!(done[..=starting.min(3)].iter().sum::<usize>(), 23);
        assert_eq!(started, (starting + 1).min(3));
    }
}

#[test]
fn a_panic_in_a_part_reaches_the_caller() {
    for hands in [1, 4] {
        let run = || share(&mut vec![(); hands], 0..9, |(), part| assert_ne!(part, 5));
        assert!(catch_unwind(AssertUnwindSafe(run)).is_err());
    }
}

/// The pressure solver pairs layers in two dimensions.
#[test]
fn parts_start_at_even_layers_and_leave_none_out() {
    for layers in 1..70 {
        for hands in 1..20 {
            let thickness = thickness(layers, hands);
            assert!(thickness > 0 && thickness.is_multiple_of(2));
            assert!(hands > 1 || thickness >= layers);
        }
    }
}

#[test]
fn a_table_holds_the_value_of_every_index() {
    for hands in [1, 3] {
        for len in [0, 1, 2, 31] {
            let mut table = vec![0; len];
            tabulate(&mut vec![(); hands], &mut table, |i| 3 * i + 1);
            assert!(table.into_iter().eq((0..len).map(|i| 3 * i + 1)));
        }
    }
}

#[test]
fn excess_threads_are_not_started() {
    for count in 0..=4 {
        let (mut done, mut parts, mut started) = ([0; 8], vec![0; count], 0);
        let builder = || {
            started += 1;
            Ok(Builder::new())
        };
        share_on(
            &mut done,
            parts.iter_mut(),
            |done, part| {
                *part += 1;
                *done += 1;
            },
            builder,
        );
        assert_eq!(parts, vec![1; count]);
        assert_eq!(done.iter().sum::<usize>(), count);
        assert_eq!(started, count.saturating_sub(1));
    }
}

#[test]
fn an_understated_size_hint_still_finishes_every_part() {
    struct Understated<I> {
        inner: I,
        upper: usize,
    }

    impl<I: Iterator> Iterator for Understated<I> {
        type Item = I::Item;

        fn next(&mut self) -> Option<Self::Item> {
            self.inner.next()
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (0, Some(self.upper))
        }
    }

    for upper in [0, 1, 2] {
        let (mut done, mut parts, mut started) = ([0; 4], [0; 11], 0);
        let iter = Understated {
            inner: parts.iter_mut(),
            upper,
        };
        share_on(
            &mut done,
            iter,
            |done, part| {
                *part += 1;
                *done += 1;
            },
            || {
                started += 1;
                Ok(Builder::new())
            },
        );
        assert_eq!(parts, [1; 11]);
        assert_eq!(done.iter().sum::<usize>(), 11);
        assert_eq!(started, upper.saturating_sub(1));
    }
}
