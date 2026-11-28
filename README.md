# Breaking the Linear-Ansatz Barrier for the Sum-of-Square-Roots Problem

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID `0009-0004-4124-1465`)

This repository contains the arXiv-ready manuscript, machine-checked Lean 4.36.0 formalization, and exact symbolic/high-precision verification scripts organized into two transparent tiers:

## Tier 1 — Explicit, Elementary, and Machine-Checked Results ($k = 2, 3, 4, 5$)

1. **Sharp Effective Lower & Upper Bounds for $k = 2$ (Theorem 1.4, Lean 4 verified):**
   - $r(n, 2) \ge \frac{1}{4} n^{-7/2}$ for every $n \ge 1$ ($4096\times$ sharper than Burnikel–Fleischer–Mehlhorn–Schirra 2000), and asymptotic floor $\bigl(\frac{8}{27} - O(n^{-4})\bigr) n^{-7/2}$.
   - Constant-norm ($M \equiv 82944$) family at $u = -4$ with $\Delta_2(m) = -\frac{3}{2} m^{-7} - 15 m^{-9} + O(m^{-11})$. (Note: $r(n, 2) = \Theta(n^{-7/2})$ was already noted separately by Qian & Wang 2006; our contribution at $k = 2$ lies in the constant-norm family and sharp effective constants.)
2. **Explicit $k = 3$ Family ($O(n^{-11/2})$, Theorem 1.2, Lean 4 verified):**
   - Tiny-integer family at $u = 5$ achieving $\Delta_3(m) = -\frac{730468750000}{7} m^{-11} + O(m^{-13})$ and $r(n, 3) \le 10^{70} / (n^5 \sqrt{n})$ for all $n \ge 3.13811 \times 10^{16}$.
3. **Compact Explicit $k = 4$ Family ($O(n^{-15/2})$, Theorem 1.3, Lean 4 verified):**
   - Compact rational family at $u = 5$ whose six rational nodes all have $\le 32$ bits (weights $\le 177$ bits, $W = 362$ bits, $c = 10$ — $188\times$ smaller than our earlier $u = 1600/379$ witness), proving $r(n, 4) \le 10^{1780} / (n^7 \sqrt{n})$ for all $n \ge 10^{232}$.
4. **Explicit Rational $k = 5$ Family ($O(n^{-19/2})$, Proposition 4.2, exact SymPy rational arithmetic):**
   - Eight distinct rational nodes at $u = 5$ ($\le 1359$ bits), signature $(+5, -3)$, moments $0 \dots 9$ identically zero, moment $10$ non-zero (`scripts/verify_k5_family.py`).
5. **Universal Algebraic Lemmas (Lean 4 verified):**
   - `UniversalLemmas.lean` formally proves the Vandermonde wall (`vandermonde_wall_moments`), the quartic leading-coefficient identity (`leading_coeff_identity`), the automatic rational square (`automatic_rational_square`), the universal $\varepsilon = 0$ quartic (`universal_D2_zero`), the universal $U_1(\xi)$ limit (`universal_U1_limit`), the unconditional non-torsion of $z = (23 + 7i\sqrt{3})/26$ (`z_center_not_root_of_unity`), and the base $k = 2$ moment realization (`base_k2_moments`).

## Tier 2 — All-$k$ Constructive Upper Bound (Proved on Paper)

- **Theorem 1.5:** For every integer $k \ge 2$,
  $$r(n, k) = O\!\left(n^{-2k + 1/2}\right),$$
  improving Qian & Wang's general-$k$ linear-radicand construction $O(n^{-2k + 3/2})$ (*Inform. Process. Lett.*, 2006) by a full factor of $n$ and strictly improving the best previously known asymptotic exponent for every $k \ge 3$.
- **Scope note:** The arithmetic-geometric and analytic steps of Theorem 1.5 (Mazur's Torsion Theorem, Kronecker density on $E(\mathbb{R})^\circ \cong S^1$, convergence of elliptic logarithms, and the inductive dipole-opening perturbation) are proved on paper and are **not** formalized in Lean. The 250-digit chain in `scripts/verify_general_k.py` (Part 2) tests *real* dipole-opening geometry and signature preservation for $k = 2 \dots 8$, not rationality over $\mathbb{Q}$.

## 7-Moment $k = 3$ Diophantine Surface ($O(n^{-13/2})$)

- **Proved symbolically (`scripts/verify_seven_moment_barrier.py`):** Exact shifted-coordinate collapse $v, E_3, E_4$; exact Hankel determinant $\det(H_4(v)) = (4v-1)^3(420v-97)/4704000$ giving the hyperbolic $(+3, -1)$ window $v \in (\frac{97}{420}, \frac{1}{4})$; $p$-adic constraint $42 \mid \operatorname{lcm}(\operatorname{denom}(y_i))$; and genus-$2$ slices.
- **Empirical observation (not a theorem):** Modular sieving over $85\,425\,298$ bounded-height rational candidates found zero non-trivial rational points.

## Repository Layout

- `paper/sum_of_square_roots.tex` & `paper/sum_of_square_roots.pdf`: Complete arXiv-ready manuscript (pure 7-bit ASCII LaTeX).
- `lean/`: Lean 4.36.0 + Mathlib formalization (`SumOfSquareRoots`, 2,231 lines + 23-line axiom audit):
  - `SumOfSquareRoots/Basic.lean`: `diff2`, `diff3`, `diff4`, `T6`, `T8`, `sqrt_one_add_approx`, `sqrt_one_add_approx8`.
  - `SumOfSquareRoots/K2Bounds.lean`: sharp $k = 2$ lower and upper bounds (`k2_lower_bound`, `k2_upper_bound`).
  - `SumOfSquareRoots/K3UpperBound.lean`: explicit $k = 3$ global upper bound (`k3_upper_bound`).
  - `SumOfSquareRoots/K4UpperBound.lean`: compact explicit $k = 4$ global upper bound (`k4_upper_bound`).
  - `SumOfSquareRoots/UniversalLemmas.lean`: universal algebraic core of the general-$k$ theory.
  - `check_axioms.lean`: Axiom audit confirming all 21 declarations use strictly `[propext, Classical.choice, Quot.sound]`.
- `scripts/verify_general_k.py`: Exact SymPy verification of universal lemmas (Part 1) + 250-digit real-geometry dipole chain for $k = 2 \dots 8$ (Part 2).
- `scripts/verify_k4_family.py`: Exact SymPy & 120-digit verification of the compact $u = 5$, $k = 4$ family (matching `K4UpperBound.lean`).
- `scripts/verify_k5_family.py`: Exact SymPy rational verification of the explicit $u = 5$, $k = 5$ family.
- `scripts/verify_seven_moment_barrier.py`: Exact SymPy verification of the 7-moment $k = 3$ algebraic collapse, $\det(H_4(v))$, mod-42 constraint, and magic-line genus-2 slice.

## Reproduction

```bash
# 1. Verify Lean 4.36.0 formalization and axiom audit
cd lean && lake build SumOfSquareRoots && lake env lean check_axioms.lean

# 2. Run all four exact symbolic & numerical verification scripts (requires sympy, mpmath)
python3 scripts/verify_general_k.py
python3 scripts/verify_k4_family.py
python3 scripts/verify_k5_family.py
python3 scripts/verify_seven_moment_barrier.py

# 3. Compile manuscript
cd paper && tectonic sum_of_square_roots.tex
```
