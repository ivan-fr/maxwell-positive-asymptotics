# Sharp Spherical Submersion & Positive Maxwell Equilibria on $S^2$

> **Main Theorem.** For $n$ strictly positive point charges confined to the unit sphere $S^2 \subset \mathbb{R}^3$, the maximum number $M^+_{S^2}(n)$ of isolated, strictly nondegenerate electrostatic equilibria satisfies
> $$M^+_{S^2}(n) \ge \left(\frac{2\sqrt{2}}{3} - o(1)\right) n^{3/2} \approx 0.942809\, n^{3/2},$$
> improving Kintali's August 2026 superlinear positive-charge lower bound $(3.596 \times 10^{-4} - o(1))\, n^{3/2}$ by a factor of **$> 2{,}621\times$**.
> Non-asymptotically, for every $D \ge 3$, $n(D) = (\lfloor D/2 \rfloor + 1)(D+1)$ positive charges on $S^2$ yield at least $N(D) = \frac{1}{3} D(D-1)(D-2)$ nondegenerate equilibria in the unit ball $B^3$, strictly overtaking the $10n$ linear slope of Arathoon–Ball–Kvalheim (July 2026) already at **$D = 21$ ($n = 242$ positive charges: $N(21) = 2{,}660 > 2{,}420$)** — over $3 \times 10^6$ times earlier than Kintali's crossover ($\approx 7.73 \times 10^8$).

**Author:** Ivan Besevic (ESIEE-IT, France — `ivan.besevic@edu.esiee-it.fr`, ORCID `0009-0004-4124-1465`)
**License:** MIT License

---

## Key Breakthroughs

1. **Theorem 1 — Closed-Form Nested Complex-Plane Harmonic Lattice** (`lean/MaxwellPositive/ComplexHarmonicLattice.lean`):
   For every $d \ge 3$, $H_d(x,y,z) = \operatorname{Re}(e^{i\pi/4}(x+iy)^{d-1}) + \operatorname{Re}(e^{i\pi/4}(y+iz)^d)$ is 3D harmonic ($\Delta H_d \equiv 0$) and admits $(d-2)(d-1)$ explicit, closed-form, pairwise distinct critical points with exact 4-line $3 \times 3$ Hessian determinant
   $$\det \operatorname{Hess} H_d(p_{j,k}) = -\frac{(d-1)(d-2)\, M^3\, y}{\|w_1\|^2 \|w_2\|^2} \neq 0.$$
   Nesting alternating planes across $d = 3, \dots, D$ yields $N(D) = \frac{1}{3} D(D-1)(D-2) \sim \frac{1}{3} D^3$ nondegenerate critical points (**$333\times$ denser** than Kintali's 12-wave packet).

2. **Theorem 2 — Sharp Spherical $D$-Design Submersion on $S^2$** (`lean/MaxwellPositive/SphericalSubmersion.lean`):
   At the $(\lfloor D/2 \rfloor + 1)(D+1) = \frac{1}{2} D^2 + O(D)$-point strictly positive Gauss–Legendre spherical $D$-design on $S^2$, the differential of the degree-$D$ spherical moment map with respect to $(\delta w, \delta t, \delta\theta)$ on $S^2$ has full rank $(D+1)^2 - 1$ for every $D \ge 1$ (**$4\times$ fewer charges** than a strength-$2D$ quadrature, yielding a $4^{3/2} = 8\times$ asymptotic boost). Proved in 12 lines via exact mod-$(D+1)$ DFT pair decoupling and Hermite double-root counting.

---

## Independent Machine Verification

### 1. Lean 4.36.0 Formalization (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

```bash
cd lean
lake exe cache get
lake build MaxwellPositive
lake env lean check_axioms.lean
```

Modules in `lean/MaxwellPositive/`:
- `ComplexHarmonicLattice.lean` — 3D harmonicity, exact `HasDerivAt` gradients, distinctness, vanishing gradient, and strict nondegeneracy (`det Hess ≠ 0`) for all odd-parity scale harmonics `H_d` ($d \ge 3$).
- `SphericalSubmersion.lean` — mod-$(D+1)$ DFT decoupling, simple & Hermite double-root counting, and dual injectivity (`spherical_submersion_dual_injective`) for all $D \ge 1$.
- `AsymptoticBound.lean` — exact $\frac{1}{3}D(D-1)(D-2)$ summation, $N(D) > 10\,n(D)$ for all $D \ge 21$, $\lim_{D\to\infty} N(D)/n(D)^{3/2} = \frac{2\sqrt{2}}{3}$, and $> 2{,}621\times$ comparison against Kintali (2026).

*Verification scope (analytically proved on paper, not formalized in Lean):* the 3D Coulomb potential $V(x) = \sum q_j / \|x - a_j\|$ and its multipole expansion, finite-dimensional duality $\to$ surjectivity of $d\Phi_D$ and local right inverse (submersion theorem), the $C^2$ off-scale tail bounds, and the Implicit Function Theorem persistence to finite positive $S^2$ Coulomb potentials (independently certified below in Rust for $D = 4, 5, 6$). See also the expanded successor repository [`maxwell-positive-asymptotics-v2`](https://github.com/ivan-fr/maxwell-positive-asymptotics-v2), which additionally formalizes even-parity scale harmonics (`HdEven`), all 9 second-partial `HasDerivAt` proofs, `nestedH_rescale`, and the all-$n$ asymptotic limit.

### 2. Pure-Rust Certifier (`pandsysroots 0.34.0` + 768/1024-bit Pandrosion V31 + 3D Krawczyk)

```bash
cd rust
cargo test --release -- --nocapture
cargo run --release
```

Independently certifies in **178 ms** (zero `f64`/`libm` trust in Krawczyk bounds):
- **Scale harmonics $H_3, H_4, H_5, H_6$** via `pandsysroots 0.34.0`: `2/2`, `6/6`, `12/12`, `20/20` real simple roots (`complete = true`).
- **Explicit exact-rational positive $S^2$ Coulomb realizations** (`data/witness_D{4,5,6}_n{15,18,28}.json`):
  - $D=4, n=15$ on $S^2$ (768-bit): **8/8** equilibria certified (`c1=4, c2=4`), $\max \|M\|_\infty = 5.65 \times 10^{-102}$, $\max |\|a_j\|^2 - 1| = 1.24 \times 10^{-140}$.
  - $D=5, n=18$ on $S^2$ (768-bit): **20/20** equilibria certified (`c1=12, c2=8`), $\max \|M\|_\infty = 5.57 \times 10^{-81}$, $\max |\|a_j\|^2 - 1| = 1.21 \times 10^{-140}$.
  - $D=6, n=28$ on $S^2$ (1024-bit): **40/40** equilibria certified (`c1=20, c2=20`), $\max \|M\|_\infty = 6.28 \times 10^{-39}$, $\max |\|a_j\|^2 - 1| = 1.11 \times 10^{-140}$.

---

## Repository Layout

- `paper/Maxwell_Positive_Asymptotics.tex` & `.pdf` — Complete self-contained manuscript.
- `lean/` — Lean 4.36.0 + Mathlib4 formalization and axiom audit.
- `rust/` — Pure-Rust certifier (`pandsysroots 0.34.0` + Pandrosion V31 dyadic Krawczyk).
- `data/` — Exact-rational ($\mathbb{Z}/10^{140}$) positive $S^2$ Coulomb witnesses for $D=4,5,6$.
- `scripts/generate_s2_witnesses.py` — High-precision witness generator (`mpmath`).
- `.github/workflows/ci.yml` — Continuous integration verifying both Lean 4 and Rust.
