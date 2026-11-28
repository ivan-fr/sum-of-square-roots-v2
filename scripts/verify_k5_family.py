"""
Exact rational verification of an explicit k = 5 quadratic family at u = 5
(8 distinct rational nodes of <= 1359 bits, signature (+5, -3), moments 0..9
identically zero, moment 10 non-zero), constructed from the compact u = 5,
k = 4 family via two Fermat quartic steps (one on E_1 from a known k = 4 node
and one on E_2 from infinity).

This proves r(n, 5) = O(n^{-19/2}) directly in exact SymPy rational arithmetic,
improving Qian & Wang (Inform. Process. Lett., 2006), r(n, 5) = O(n^{-17/2}),
by a full factor of n.
"""

import sympy as sp


def disc_2atom(m):
    det = sp.expand(m[1] ** 2 - m[0] * m[2])
    s_num = sp.expand(-m[2] * m[1] + m[3] * m[0])
    p_num = sp.expand(-m[1] * m[3] + m[2] ** 2)
    return s_num, p_num, det, sp.expand(s_num**2 - 4 * p_num * det)


def shift_moments(m, r):
    return [sp.expand(m[i + 1] - r * m[i]) for i in range(len(m) - 1)]


def fermat_from_inf(poly_expr, var):
    p = sp.Poly(poly_expr, var)
    c4, c3, c2, c1, c0 = [sp.Rational(p.nth(i)) for i in [4, 3, 2, 1, 0]]
    assert c4 > 0
    sn, ok1 = sp.integer_nthroot(c4.p, 2)
    sd, ok2 = sp.integer_nthroot(c4.q, 2)
    assert ok1 and ok2
    av = sp.Rational(sn, sd)
    bv = c3 / (2 * av)
    gv = (c2 - bv**2) / (2 * av)
    denom = 2 * bv * gv - c1
    assert denom != 0
    x0 = (c0 - gv**2) / denom
    y0 = abs(av * x0**2 + bv * x0 + gv)
    assert p.eval(x0) == y0**2
    return x0, y0


def fermat_from_point(poly_expr, var, x_pt):
    z = sp.Symbol("z")
    p = sp.Poly(poly_expr, var)
    val = sp.Rational(p.eval(x_pt))
    assert val > 0
    q = sp.expand(z**4 * poly_expr.subs(var, x_pt + 1 / z))
    z0, _ = fermat_from_inf(q, z)
    x0 = x_pt + 1 / z0
    val0 = sp.Rational(p.eval(x0))
    sn, ok1 = sp.integer_nthroot(val0.p, 2)
    sd, ok2 = sp.integer_nthroot(val0.q, 2)
    assert ok1 and ok2
    return x0, sp.Rational(sn, sd)


def main():
    u_val = sp.Integer(5)
    mu = []
    for m in range(12):
        bm = sp.binomial(sp.Rational(1, 2), m)
        s = sum(
            sp.binomial(sp.Rational(1, 2), m + j)
            * sp.binomial(m + j, 2 * j)
            * (u_val**j)
            for j in range(m + 1)
        )
        mu.append(sp.simplify(2 * s / bm))

    # Start from 4 nodes of the compact u = 5, k = 4 solution and use a 5th k = 4 node
    # (whose D_1 evaluation is an exact rational square by Lemma 2.2(2)) for the E_1 step.
    prefix = [
        sp.Rational(-11, 4),
        sp.Rational(-7, 4),
        sp.Rational(1, 8),
        sp.Rational(-2304476651, 923949684),
    ]
    x_known = sp.Rational(-1950401, 4041576)

    t_var = sp.Symbol("t")
    m_cur = list(mu)
    for r in prefix:
        m_cur = shift_moments(m_cur, r)

    # Step 1: Fermat tangent on E_1 from known rational point x_known
    m_sh1 = shift_moments(m_cur, t_var)
    _, _, _, D1_poly = disc_2atom(m_sh1[:4])
    t5, _ = fermat_from_point(D1_poly, t_var, x_known)
    m_cur = [val.subs(t_var, t5) for val in m_sh1]

    # Step 2: Fermat tangent on E_2(t5) from infinity (leading coeff = D1(t5) = square)
    m_sh2 = shift_moments(m_cur, t_var)
    _, _, _, D2_poly = disc_2atom(m_sh2[:4])
    t6, _ = fermat_from_inf(D2_poly, t_var)
    m_cur = [val.subs(t_var, t6) for val in m_sh2]

    # Solve final 2-atom Prony quadratic
    s_n, p_n, det_v, d_n = disc_2atom(m_cur[:4])
    assert det_v != 0 and d_n > 0
    sn, ok1 = sp.integer_nthroot(d_n.p, 2)
    sd, ok2 = sp.integer_nthroot(d_n.q, 2)
    assert ok1 and ok2
    rdisc = sp.Rational(sn, sd) / abs(det_v)
    s_v = s_n / det_v
    t7 = (-s_v - rdisc) / 2
    t8 = (-s_v + rdisc) / 2

    ts = prefix + [t5, t6, t7, t8]
    assert len(set(ts)) == 8, "Nodes are not pairwise distinct!"

    V = sp.Matrix(8, 8, lambda i, j: ts[j] ** i)
    w = list(V.LUsolve(sp.Matrix(mu[:8])))
    pos = sum(1 for v in w if v > 0)
    neg = sum(1 for v in w if v < 0)
    assert pos == 5 and neg == 3, f"Unexpected signature (+{pos}, -{neg})"

    for m in range(10):
        diff_m = sum(w[j] * (ts[j] ** m) for j in range(8)) - mu[m]
        assert diff_m == 0, f"Moment {m} mismatch!"
    err10 = sum(w[j] * (ts[j] ** 10) for j in range(8)) - mu[10]
    assert err10 != 0

    print(f"Explicit rational k = 5 family at u = {u_val}")
    print("8 distinct rational nodes (bit lengths of numer/denom):")
    for idx, (ti, wi) in enumerate(zip(ts, w), 1):
        print(
            f"  i={idx}: t_i ≈ {float(ti):+12.6f} (bits {ti.p.bit_length()}/{ti.q.bit_length()}), "
            f"w_i ≈ {float(wi):+.4e} ({'+' if wi > 0 else '-'}, bits {wi.p.bit_length()}/{wi.q.bit_length()})"
        )
    print(f"Signature: (+{pos}, -{neg})")
    print("Exact moments 0..9 all zero: True")
    print(f"Moment 10 residual ≈ {float(err10):.6e} != 0")
    print("[OK] Explicit k = 5 family verified in exact rational arithmetic: r(n, 5) = O(n^{-19/2})!")


if __name__ == "__main__":
    main()
