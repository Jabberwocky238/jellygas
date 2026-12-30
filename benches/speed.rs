//! How long the interpreter and machine code take, and compiling: `cargo bench`.

use std::num::NonZeroUsize;
use std::path::Path;
use std::time::{Duration, Instant};

use functable::{Executor, MultiThreadExecutor, SingleThreadExecutor};
use jellygas::{After, Engine, Isa, Module, Never, Program};

const RUNS: [(&str, &str, &[u64]); 6] = [
    ("floats", "mandelbrot", &[300, 200]),
    ("memory", "primes", &[65000]),
    ("loops", "table", &[1500, 1500]),
    ("objects", "sum", &[1_000_000]),
    ("objects", "list", &[100_000]),
    ("calls", "fib", &[25]),
];

fn module(name: &str) -> Module {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/j8s/{name}.j8s"));
    Module::parse(&std::fs::read_to_string(path).expect("a fixture")).expect("a sound module")
}

/// The shortest of some runs.
fn least(mut f: impl FnMut() -> Duration) -> f64 {
    (0..9).map(|_| f()).min().expect("some runs").as_secs_f64() * 1e3
}

fn main() {
    let backend = Isa::default().backend();
    println!("{:<12}{:>14}{:>14}", "", "interpreted", "compiled");
    for (file, name, args) in RUNS {
        let m = module(file);
        let f = m.functions.iter().position(|f| f.name == name).expect("the function");
        let f = u32::try_from(f).expect("a few functions");
        let [interpreted, compiled] = [false, true].map(|compiled| {
            least(|| {
                let mut e = Engine::new(Program::new(m.clone()).expect("a sound module"), &backend, Never).expect("an engine");
                if compiled {
                    e.compile(&SingleThreadExecutor, &[(f, 0)]).remove(0).expect("code");
                }
                let start = Instant::now();
                e.run(f, args, i64::MAX).expect("a result");
                start.elapsed()
            })
        });
        println!("{name:<12}{interpreted:>11.3} ms{compiled:>11.3} ms");
    }
    let modules: Vec<Module> = ["calls", "floats", "loops", "memory", "numbers", "objects", "throws"].map(module).into();
    // A module at a time
    let whole: Vec<_> = modules.iter().map(|m| (m, (0..).zip(&m.functions).map(|(f, _)| (f, 0)).collect::<Vec<_>>())).collect();
    println!();
    for threads in [1, 2, 4, 8] {
        let exec = MultiThreadExecutor::from(NonZeroUsize::new(threads).expect("some"));
        let all = least(|| {
            let engines: Vec<_> = whole.iter().map(|(m, _)| Engine::new(Program::new((*m).clone()).expect("a sound module"), &backend, Never).expect("an engine")).collect();
            let start = Instant::now();
            for (e, (_, what)) in engines.iter().zip(&whole) {
                assert!(e.compile(&exec, what).iter().all(Result::is_ok));
            }
            start.elapsed()
        });
        println!("compiled by {threads}{all:>25.3} ms");
    }
    println!();
    // The first run of each, which is interpreted until its machine code is there: what the thread waits for
    let exec = MultiThreadExecutor::from(NonZeroUsize::new(4).expect("some"));
    for (file, name, args) in RUNS {
        let m = module(file);
        let f = m.function(name).expect("the function");
        let [here, behind] = [false, true].map(|behind| {
            least(|| {
                exec.scope(|s| {
                    let e = Engine::new(Program::new(m.clone()).expect("a sound module"), &backend, After(100)).expect("an engine");
                    let mut e = if behind { e.behind(s) } else { e };
                    let start = Instant::now();
                    e.run(f, args, i64::MAX).expect("a result");
                    start.elapsed()
                })
            })
        });
        println!("{name:<12}{here:>11.3} ms{behind:>11.3} ms");
    }
}
