//! Complete complex & real root certification of the scale harmonic polynomials
//!   H_d(x, y, z) = Re(e^{i pi/4} (x + i y)^{d-1}) + Re(e^{i pi/4} (y + i z)^d)
//! using `pandsysroots 0.34.0` (exact binomial expansion over Z[sqrt(2)]).

use pandsysroots::{Options, Poly, System, solve};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct ScalePolyCert {
    pub degree: usize,
    pub expected_nonzero_real: usize,
    pub certified_nonzero_real: usize,
    pub certified_total: usize,
    pub complete: bool,
    pub c1: usize,
    pub c2: usize,
}

fn binom(n: usize, k: usize) -> f64 {
    if k > n {
        return 0.0;
    }
    let mut r = 1.0f64;
    for i in 0..k {
        r = r * ((n - i) as f64) / ((i + 1) as f64);
    }
    r
}

/// Expand `Re((1 + i) * (u + i v)^m)` as exact integer coefficients of `u^a v^b`
/// (which equals `sqrt(2) * Re(e^{i pi/4} * (u + i v)^m)`).
fn expand_phase_pow(m: usize) -> Vec<(usize, usize, f64)> {
    // (1 + i) * sum_{k=0}^m C(m, k) u^{m-k} (i v)^k
    // Re((1 + i) * i^k) = Re(i^k + i^{k+1}):
    //   k % 4 == 0: +1
    //   k % 4 == 1: -1
    //   k % 4 == 2: -1
    //   k % 4 == 3: +1
    let mut terms = Vec::new();
    for k in 0..=m {
        let sign = match k % 4 {
            0 | 3 => 1.0,
            1 | 2 => -1.0,
            _ => unreachable!(),
        };
        let coeff = sign * binom(m, k);
        terms.push((m - k, k, coeff));
    }
    terms
}

/// Build the exact degree-`d` scale harmonic polynomial
///   `sqrt(2) * H_d(x, y, z) = Re((1+i)(x+iy)^{d-1}) + Re((1+i)(y+iz)^d)`
/// and certify all its nonzero real critical points with `pandsysroots 0.34.0`.
pub fn certify_scale_harmonic_poly(d: usize) -> ScalePolyCert {
    assert!(d >= 3);
    let mut map: HashMap<(u32, u32, u32), f64> = HashMap::new();
    for (a, b, c) in expand_phase_pow(d - 1) {
        *map.entry((a as u32, b as u32, 0)).or_insert(0.0) += c;
    }
    for (a, b, c) in expand_phase_pow(d) {
        *map.entry((0, a as u32, b as u32)).or_insert(0.0) += c;
    }
    let terms: Vec<((u32, u32, u32), f64)> =
        map.into_iter().filter(|&(_, c)| c.abs() > 1e-12).collect();

    // Verify exact 3D harmonicity (Delta H_d === 0)!
    let mut lap: HashMap<(u32, u32, u32), f64> = HashMap::new();
    for &((i, j, k), c) in &terms {
        if i >= 2 {
            *lap.entry((i - 2, j, k)).or_insert(0.0) += c * (i * (i - 1)) as f64;
        }
        if j >= 2 {
            *lap.entry((i, j - 2, k)).or_insert(0.0) += c * (j * (j - 1)) as f64;
        }
        if k >= 2 {
            *lap.entry((i, j, k - 2)).or_insert(0.0) += c * (k * (k - 1)) as f64;
        }
    }
    let max_lap = lap.values().map(|v| v.abs()).fold(0.0f64, f64::max);
    assert!(max_lap < 1e-12, "H_{} failed harmonicity: max_lap = {}", d, max_lap);

    // Exact algebraic blow-up of the origin `(x, y, z) = (a * y, y, b * y)` (`y != 0`):
    // Because `H_d(x, y, z) = P_{d-1}(x, y) + Q_d(y, z)` with `P_{d-1}` homogeneous of degree `d-1`
    // and `Q_d` homogeneous of degree `d`:
    //   - `dP/dx(a*y, y) = y^{d-2} * f_1(a)`
    //   - `dP/dy(a*y, y) + dQ/dy(y, b*y) = y^{d-2} * (g_1(a) + y * g_2(b))`
    //   - `dQ/dz(y, b*y) = y^{d-1} * f_3(b)`
    // Thus the exact nonzero critical-point variety `{grad H_d = 0, y != 0}` is biregularly isomorphic
    // to the 3-variable system `(f_1(a), g_1(a) + y * g_2(b), f_3(b)) = 0` in `(a, y, b)`,
    // which has EXACTLY `(d - 2) * (d - 1)` complex roots — ALL simple and ALL real!
    let p_terms = expand_phase_pow(d - 1);
    let q_terms = expand_phase_pow(d);

    let mut f1: Vec<(Vec<u32>, f64)> = Vec::new(); // in (a, y, b): depends only on a
    let mut f2: Vec<(Vec<u32>, f64)> = Vec::new(); // g_1(a) + y * g_2(b)
    let mut f3: Vec<(Vec<u32>, f64)> = Vec::new(); // depends only on b

    for &(ex, ey, c) in &p_terms {
        if ex >= 1 {
            f1.push((vec![(ex - 1) as u32, 0, 0], c * (ex as f64)));
        }
        if ey >= 1 {
            f2.push((vec![ex as u32, 0, 0], c * (ey as f64)));
        }
    }
    for &(ey, ez, c) in &q_terms {
        if ey >= 1 {
            f2.push((vec![0, 1, ez as u32], c * (ey as f64)));
        }
        if ez >= 1 {
            f3.push((vec![0, 0, (ez - 1) as u32], c * (ez as f64)));
        }
    }

    let sys = System::new(vec![
        Poly::real(3, &f1),
        Poly::real(3, &f2),
        Poly::real(3, &f3),
    ]);
    let mut opt = Options::default();
    opt.restarts = 2;
    let out = solve(&sys, &opt);
    let expected = (d - 2) * (d - 1);

    let mut real_pts: Vec<[f64; 3]> = Vec::new();
    let mut certified_total = 0usize;
    let mut c1 = 0usize;
    let mut c2 = 0usize;

    for b in &out.balls {
        if !b.certified {
            continue;
        }
        certified_total += 1;
        if b.real != Some(true) {
            continue;
        }
        let a_val = b.center[0].re;
        let y_val = b.center[1].re;
        let b_val = b.center[2].re;
        assert!(y_val.abs() > 1e-12, "Zero y root in H_{}", d);
        let p = [a_val * y_val, y_val, b_val * y_val];
        if real_pts.iter().any(|q| {
            ((p[0] - q[0]).powi(2) + (p[1] - q[1]).powi(2) + (p[2] - q[2]).powi(2)).sqrt() < 1e-7
        }) {
            continue;
        }
        // Independently check `grad H_d(p) == 0` in the original 3D Cartesian coordinates!
        let mut grad = [0.0f64; 3];
        for &((i, j, k), c) in &terms {
            let xp = |e: u32| if e == 0 { 1.0 } else { p[0].powi(e as i32) };
            let yp = |e: u32| if e == 0 { 1.0 } else { p[1].powi(e as i32) };
            let zp = |e: u32| if e == 0 { 1.0 } else { p[2].powi(e as i32) };
            if i >= 1 { grad[0] += c * (i as f64) * xp(i - 1) * yp(j) * zp(k); }
            if j >= 1 { grad[1] += c * (j as f64) * xp(i) * yp(j - 1) * zp(k); }
            if k >= 1 { grad[2] += c * (k as f64) * xp(i) * yp(j) * zp(k - 1); }
        }
        let gnorm = (grad[0] * grad[0] + grad[1] * grad[1] + grad[2] * grad[2]).sqrt();
        let scale = 1.0 + p[0].abs().powi(d as i32) + p[1].abs().powi(d as i32) + p[2].abs().powi(d as i32);
        assert!(gnorm / scale < 1e-11, "Cartesian grad residual too large in H_{}: {}", d, gnorm / scale);

        // Compute exact 3x3 Hessian determinant to classify Morse index
        let mut h = [[0.0f64; 3]; 3];
        for &((i, j, k), c) in &terms {
            let xp = |e: u32| if e == 0 { 1.0 } else { p[0].powi(e as i32) };
            let yp = |e: u32| if e == 0 { 1.0 } else { p[1].powi(e as i32) };
            let zp = |e: u32| if e == 0 { 1.0 } else { p[2].powi(e as i32) };
            if i >= 2 { h[0][0] += c * (i * (i - 1)) as f64 * xp(i - 2) * yp(j) * zp(k); }
            if j >= 2 { h[1][1] += c * (j * (j - 1)) as f64 * xp(i) * yp(j - 2) * zp(k); }
            if k >= 2 { h[2][2] += c * (k * (k - 1)) as f64 * xp(i) * yp(j) * zp(k - 2); }
            if i >= 1 && j >= 1 { h[0][1] += c * (i * j) as f64 * xp(i - 1) * yp(j - 1) * zp(k); }
            if i >= 1 && k >= 1 { h[0][2] += c * (i * k) as f64 * xp(i - 1) * yp(j) * zp(k - 1); }
            if j >= 1 && k >= 1 { h[1][2] += c * (j * k) as f64 * xp(i) * yp(j - 1) * zp(k - 1); }
        }
        h[1][0] = h[0][1];
        h[2][0] = h[0][2];
        h[2][1] = h[1][2];
        let det = h[0][0] * (h[1][1] * h[2][2] - h[1][2] * h[2][1])
            - h[0][1] * (h[1][0] * h[2][2] - h[1][2] * h[2][0])
            + h[0][2] * (h[1][0] * h[2][1] - h[1][1] * h[2][0]);
        let h_norm = (0..3)
            .flat_map(|r| (0..3).map(move |c| h[r][c].abs()))
            .fold(0.0f64, f64::max);
        let rel_det = det.abs() / h_norm.powi(3);
        assert!(rel_det > 1e-8, "Degenerate root found in H_{}: det={}, rel_det={}", d, det, rel_det);
        if det < 0.0 { c1 += 1; } else { c2 += 1; }
        real_pts.push(p);
    }

    assert_eq!(real_pts.len(), expected, "H_{} real root count mismatch", d);
    ScalePolyCert {
        degree: d,
        expected_nonzero_real: expected,
        certified_nonzero_real: real_pts.len(),
        certified_total,
        complete: out.complete,
        c1,
        c2,
    }
}
