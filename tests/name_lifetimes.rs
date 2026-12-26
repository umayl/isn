use isn::api::{Coordinate, Model, Reading, Value};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering};
use std::sync::{Arc, Barrier};

struct CountingAllocator;

// Count live large allocations rather than RSS, which an allocator may retain after freeing.
const LARGE: usize = 4096;
static LIVE_LARGE: AtomicIsize = AtomicIsize::new(0);

fn counted(size: usize) -> isize {
    if size >= LARGE { size as isize } else { 0 }
}

unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            LIVE_LARGE.fetch_add(counted(layout.size()), Ordering::Relaxed);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_LARGE.fetch_sub(counted(layout.size()), Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            LIVE_LARGE.fetch_add(counted(new_size) - counted(layout.size()), Ordering::Relaxed);
        }
        new_ptr
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

fn expression(reading: Reading) -> String {
    match reading {
        Reading::Value { value: Value::Expression(value), .. } => value.display,
        other => panic!("expected expression, got {other:?}"),
    }
}

#[test]
fn names_follow_their_owners_across_recompiles_and_concurrent_programs() {
    let first = Model::compile("value: first_name");
    let second = Model::compile("value: second_name");
    assert!(first.diagnostics().is_empty());
    assert!(second.diagnostics().is_empty());
    let first_query = first.query("value").unwrap();
    let second_query = second.query("value").unwrap();
    drop(first);
    drop(second);

    let barrier = Arc::new(Barrier::new(2));
    std::thread::scope(|scope| {
        let first_barrier = Arc::clone(&barrier);
        let a = scope.spawn(move || {
            first_barrier.wait();
            expression(first_query.read(&Coordinate::integer(0), None))
        });
        let b = scope.spawn(move || {
            barrier.wait();
            expression(second_query.read(&Coordinate::integer(0), None))
        });
        assert_eq!(a.join().unwrap(), "first_name");
        assert_eq!(b.join().unwrap(), "second_name");
    });

    let survivor = Model::compile("value: retained_name").query("value").unwrap();
    // Warm up any one-time compiler allocations before measuring repeated compilations.
    drop(Model::compile("warmup: free_name"));
    let baseline = LIVE_LARGE.load(Ordering::Relaxed);
    for i in 0..128 {
        let padding = "a".repeat(8192);
        let source = format!("name_{i}_{padding}: free_{i}_{padding}");
        let model = Model::compile(&source);
        assert!(model.diagnostics().is_empty(), "{:?}", model.diagnostics());
        drop(model);
    }
    let retained = LIVE_LARGE.load(Ordering::Relaxed) - baseline;
    assert!(retained < 128 * 1024, "recompiling retained {retained} bytes of large allocations");
    assert_eq!(expression(survivor.read(&Coordinate::integer(0), None)), "retained_name");
}
