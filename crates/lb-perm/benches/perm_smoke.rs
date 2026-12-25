// SPDX-License-Identifier: MIT OR Apache-2.0
//! Criterion benchmark harness smoke check (`WO-00`).

use criterion::{black_box, criterion_group, criterion_main, Criterion};

fn bench_version(c: &mut Criterion) {
    c.bench_function("crate_version", |b| {
        b.iter(|| black_box(lb_perm::crate_version()));
    });
}

criterion_group!(benches, bench_version);
criterion_main!(benches);
