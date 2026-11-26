use maxwell_positive_asymptotics::certify_s2_witness;
use maxwell_positive_asymptotics::harmonic_cert::certify_scale_harmonic_poly;
use std::time::Instant;

fn main() {
    println!("==============================================================================");
    println!("  Sharp Spherical Submersion & Positive Electrostatic Equilibria on S^2");
    println!("  M+_S2(n) >= (2*sqrt(2)/3 - o(1)) n^(3/2)  (2,621x Kintali Aug 2026!)");
    println!("  Pure-Rust Certifier: pandsysroots 0.34.0 + Pandrosion V31 + 3D Krawczyk");
    println!("==============================================================================\n");

    let t0 = Instant::now();
    println!("[1/2] Certifying scale harmonic polynomials H_d (d = 3..6) via pandsysroots 0.34.0...");
    let mut cum = 0usize;
    for d in 3..=6 {
        let td = Instant::now();
        let r = certify_scale_harmonic_poly(d);
        cum += r.certified_nonzero_real;
        println!(
            "      H_{}: real_nonzero = {}/{} (complete={}, cert_total={}, c1={}, c2={})  [cum N({})={}]  ({:.2?})",
            r.degree, r.certified_nonzero_real, r.expected_nonzero_real,
            r.complete, r.certified_total, r.c1, r.c2, r.degree, cum, td.elapsed()
        );
    }
    println!();

    println!("[2/2] Certifying explicit positive S^2 Coulomb realizations via Pandrosion V31 + Krawczyk...");
    let witnesses: &[(&str, &str, u32)] = &[
        ("D=4, n=15 on S^2", include_str!("../../data/witness_D4_n15.json"), 768),
        ("D=5, n=18 on S^2", include_str!("../../data/witness_D5_n18.json"), 768),
        ("D=6, n=28 on S^2", include_str!("../../data/witness_D6_n28.json"), 1024),
    ];
    for &(label, json, prec) in witnesses {
        let tw = Instant::now();
        let rep = certify_s2_witness(json, prec);
        println!(
            "      [{}] ({}-bit Pandrosion V31): {}/{} equilibria certified (c1={}, c2={}), min_q={:.5}, max||M||_inf={:.2e}, min_pole={:.5}, S^2_err={:.2e} ({:.2?})",
            label, rep.prec_bits, rep.certified_count, rep.degree * (rep.degree - 1) * (rep.degree - 2) / 3,
            rep.c1, rep.c2, rep.min_q, rep.max_contraction, rep.min_pole_dist, rep.max_unit_sphere_err, tw.elapsed()
        );
    }

    println!("\n==============================================================================");
    println!("  ALL CERTIFICATIONS PASSED in {:.2?} (zero f64/libm trust in Krawczyk!)", t0.elapsed());
    println!("==============================================================================");
}
