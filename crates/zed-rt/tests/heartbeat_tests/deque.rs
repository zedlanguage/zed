//! Unit and multi-threaded concurrency stress tests for the Chase–Lev
//! work-stealing deque (`WorkWorker`, `WorkStealer`, `work_deque`).

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;

use zed_rt::{DequeError, MIN_DEQUE_CAPACITY, Steal, work_deque};

#[derive(Debug)]
struct DropTracked {
    id: usize,
    drops: Arc<AtomicUsize>,
}

impl Drop for DropTracked {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn deque_validation_rejects_invalid_capacities() {
    let cases = [
        (0, 8),
        (2, 8),
        (3, 8),
        (6, 16),
        (4, 12),
        (16, 8),
        (MIN_DEQUE_CAPACITY - 1, 16),
    ];
    for (init, max) in cases {
        let err = work_deque::<usize>(init, max).err().unwrap();
        assert_eq!(err, DequeError::InvalidCapacity { initial: init, max });
        let msg = err.to_string();
        assert!(msg.contains("invalid work-stealing deque capacity"));
    }
    let full = DequeError::Full { capacity: 16 };
    assert!(full.to_string().contains("16"));
}

#[test]
fn deque_lifo_owner_pop_and_fifo_thief_steal_order() {
    let (worker, stealer) = work_deque::<usize>(4, 64).unwrap();
    assert!(worker.is_empty());
    assert!(stealer.is_empty());
    assert_eq!(worker.len(), 0);
    assert_eq!(worker.pop(), None);
    assert_eq!(stealer.steal(), Steal::Empty);

    for v in 1..=6 {
        worker.push(v).unwrap();
    }
    assert!(!worker.is_empty());
    assert!(!stealer.is_empty());
    assert_eq!(worker.len(), 6);

    // FIFO steal from top: oldest items first (1, 2).
    assert_eq!(stealer.steal(), Steal::Success(1));
    assert_eq!(stealer.steal(), Steal::Success(2));

    // LIFO pop from bottom: newest items first (6, 5, 4, 3).
    assert_eq!(worker.pop(), Some(6));
    assert_eq!(worker.pop(), Some(5));
    assert_eq!(worker.pop(), Some(4));
    assert_eq!(worker.pop(), Some(3));

    assert_eq!(worker.pop(), None);
    assert_eq!(stealer.steal(), Steal::Empty);
    assert!(worker.is_empty());
    assert!(stealer.is_empty());
}

#[test]
fn deque_grows_powers_of_two_and_respects_max_cap_zero_leak() {
    let drops = Arc::new(AtomicUsize::new(0));
    let (worker, stealer) = work_deque::<DropTracked>(4, 16).unwrap();

    for id in 0..16 {
        worker
            .push(DropTracked {
                id,
                drops: Arc::clone(&drops),
            })
            .unwrap();
    }
    assert_eq!(worker.len(), 16);
    assert_eq!(drops.load(Ordering::Relaxed), 0);

    // 17th push must reject with `Full` and drop the rejected value immediately.
    let err = worker
        .push(DropTracked {
            id: 999,
            drops: Arc::clone(&drops),
        })
        .unwrap_err();
    assert_eq!(err, DequeError::Full { capacity: 16 });
    assert_eq!(drops.load(Ordering::Relaxed), 1);

    let mut seen = Vec::new();
    for _ in 0..6 {
        let stolen = stealer.steal();
        assert!(matches!(stolen, Steal::Success(_)), "got {stolen:?}");
        if let Steal::Success(item) = stolen {
            seen.push(item.id);
        }
    }
    while let Some(item) = worker.pop() {
        seen.push(item.id);
    }
    seen.sort_unstable();
    assert_eq!(seen, (0..16).collect::<Vec<_>>());
    assert_eq!(drops.load(Ordering::Relaxed), 17);
}

#[test]
fn deque_drop_reclaims_unconsumed_items_zero_leak() {
    // Empty deque drop path (`b - t <= 0`).
    {
        let (w, s) = work_deque::<DropTracked>(4, 16).unwrap();
        let s2 = s.clone();
        drop(w);
        drop(s);
        drop(s2);
    }

    // Non-empty grown deque drop path (`[top..bottom)` reclamation).
    let drops = Arc::new(AtomicUsize::new(0));
    {
        let (worker, stealer) = work_deque::<DropTracked>(4, 64).unwrap();
        let stealer_clone = stealer.clone();
        for id in 0..25 {
            worker
                .push(DropTracked {
                    id,
                    drops: Arc::clone(&drops),
                })
                .unwrap();
        }
        for _ in 0..5 {
            assert!(matches!(stealer_clone.steal(), Steal::Success(_)));
        }
        for _ in 0..4 {
            assert!(worker.pop().is_some());
        }
        assert_eq!(drops.load(Ordering::Relaxed), 9);
        assert_eq!(worker.len(), 16);
    }
    assert_eq!(drops.load(Ordering::Relaxed), 25);
}

#[test]
fn deque_last_element_race_and_multithread_stress_exactly_once() {
    // Part A: tight single-element contention exercises `diff == 0` CAS and `Steal::Retry`.
    const RACES: usize = 3_000;
    let (worker, stealer) = work_deque::<usize>(4, 64).unwrap();
    let done = Arc::new(AtomicBool::new(false));
    let seen_a: Arc<Vec<AtomicUsize>> = Arc::new((0..RACES).map(|_| AtomicUsize::new(0)).collect());

    let mut thieves = Vec::new();
    for _ in 0..3 {
        let s = stealer.clone();
        let d = Arc::clone(&done);
        let counts = Arc::clone(&seen_a);
        thieves.push(thread::spawn(move || {
            loop {
                match s.steal() {
                    Steal::Success(id) => {
                        counts[id].fetch_add(1, Ordering::Relaxed);
                    }
                    Steal::Retry => std::hint::spin_loop(),
                    Steal::Empty => {
                        if d.load(Ordering::Acquire) {
                            break;
                        }
                        thread::yield_now();
                    }
                }
            }
        }));
    }

    for id in 0..RACES {
        worker.push(id).unwrap();
        if let Some(popped) = worker.pop() {
            seen_a[popped].fetch_add(1, Ordering::Relaxed);
        }
    }
    done.store(true, Ordering::Release);
    for h in thieves {
        h.join().unwrap();
    }
    while let Some(rem) = worker.pop() {
        seen_a[rem].fetch_add(1, Ordering::Relaxed);
    }
    for (id, slot) in seen_a.iter().enumerate() {
        assert_eq!(
            slot.load(Ordering::Relaxed),
            1,
            "single-element race item {id} not consumed exactly once"
        );
    }

    // Part B: 50,000 items pushed with growth + concurrent owner pops + 4 thieves.
    const TOTAL: usize = 50_000;
    let (worker, stealer) = work_deque::<usize>(4, 65_536).unwrap();
    let done_b = Arc::new(AtomicBool::new(false));
    let seen_b: Arc<Vec<AtomicUsize>> = Arc::new((0..TOTAL).map(|_| AtomicUsize::new(0)).collect());

    let mut thieves_b = Vec::new();
    for _ in 0..4 {
        let s = stealer.clone();
        let d = Arc::clone(&done_b);
        let counts = Arc::clone(&seen_b);
        thieves_b.push(thread::spawn(move || {
            loop {
                match s.steal() {
                    Steal::Success(id) => {
                        counts[id].fetch_add(1, Ordering::Relaxed);
                    }
                    Steal::Retry => std::hint::spin_loop(),
                    Steal::Empty => {
                        if d.load(Ordering::Acquire) {
                            break;
                        }
                        thread::yield_now();
                    }
                }
            }
        }));
    }

    for id in 0..TOTAL {
        worker.push(id).unwrap();
        if id % 3 == 0
            && let Some(popped) = worker.pop()
        {
            seen_b[popped].fetch_add(1, Ordering::Relaxed);
        }
    }
    while let Some(popped) = worker.pop() {
        seen_b[popped].fetch_add(1, Ordering::Relaxed);
    }
    done_b.store(true, Ordering::Release);
    for h in thieves_b {
        h.join().unwrap();
    }
    while let Some(rem) = worker.pop() {
        seen_b[rem].fetch_add(1, Ordering::Relaxed);
    }
    for (id, slot) in seen_b.iter().enumerate() {
        assert_eq!(
            slot.load(Ordering::Relaxed),
            1,
            "stress item {id} not consumed exactly once"
        );
    }
}
