#!/usr/bin/env python3
"""rv9: the sign of the Delta-term in Lemma 3 of MR1405591.

u: real polynomial in z1, z1bar, z2, z2bar.  theta_jk = d_j dbar_k u, theta = i sum theta_jk dxi_j ^ dxibar_k.
L(xi, z) = log(1 - xi1 z1bar) log(1 - xi2bar z2) = sum_{m,k>=1} xi1^m xi2bar^k z1bar^m z2^k / (m k).
For each (m, k) the coefficient of z1bar^m z2^k in   I(z) = i int_Delta d(L ^ theta)   is computed by an explicit
parametrization of Delta, (rho, a, b) -> (rho e^{ia}, rho e^{ib}), with the orientation of Delta found from a
determinant in R^4 (outward normal first), for the two domains.  Then the coefficients of frequency (-m, k) of
  u - W - s/(2 pi^2) Re I,    W = (1/pi) { int log|1 - xi1 z1bar| i theta11 dxi1 ^ dxi1bar + ... },
are computed: the boundary formula is right (up to a pluriharmonic function) iff all of them vanish."""
import numpy as np

rng = np.random.default_rng(7)
Nphi, Nrho = 32, 24
x, w = np.polynomial.legendre.leggauss(Nrho)
rho, wr = (x + 1) / 2, w / 2
ang = 2 * np.pi * np.arange(Nphi) / Nphi


class Poly(dict):                                # {(a, b, c, d): coef} = coef z1^a z1bar^b z2^c z2bar^d
    def d(self, i):
        r = Poly()
        for e, v in self.items():
            if e[i]:
                f = list(e); f[i] -= 1
                r[tuple(f)] = r.get(tuple(f), 0) + v * e[i]
        return r

    def __call__(self, z1, z2):
        s = np.zeros(np.broadcast(z1, z2).shape, complex)
        for (a, b, c, d), v in self.items():
            s = s + v * z1**a * np.conj(z1)**b * z2**c * np.conj(z2)**d
        return s


def real(p):
    r = Poly()
    for (a, b, c, d), v in p.items():
        r[(a, b, c, d)] = r.get((a, b, c, d), 0) + v / 2
        r[(b, a, d, c)] = r.get((b, a, d, c), 0) + np.conj(v) / 2
    return r


def orientation(domain):
    """sign of (rho, a, b) on Delta as the boundary of the domain, C^2 oriented by dx1 dy1 dx2 dy2."""
    r, a, b = 0.6, 0.4, 1.9
    e1, e2 = np.exp(1j * a), np.exp(1j * b)
    vec = lambda p, q: [p.real, p.imag, q.real, q.imag]
    out = vec(-e1, e2) if domain == '|xi2|<|xi1|' else vec(e1, -e2)     # outward: |xi2|-|xi1| grows
    M = np.array([out, vec(e1, e2), vec(1j * r * e1, 0j), vec(0j, 1j * r * e2)])
    return np.sign(np.linalg.det(M))


def delta_coeff(u, m, k):
    """int i d(L_mk theta) over (rho, a, b), L_mk = xi1^m xi2bar^k / (m k), in the order (rho, a, b)."""
    R, A, B = np.meshgrid(rho, ang, ang, indexing='ij')
    x1, x2 = R * np.exp(1j * A), R * np.exp(1j * B)
    th = [[u.d(2 * j).d(2 * l + 1)(x1, x2) for l in range(2)] for j in range(2)]
    T = [[np.exp(1j * A), np.exp(1j * B)],               # d/drho of (xi1, xi2)
         [1j * x1, 0 * x2], [0 * x1, 1j * x2]]           # d/da, d/db
    dL = [m * x1**(m - 1) * np.conj(x2)**k / (m * k) * T[i][0]
          + k * x1**m * np.conj(x2)**(k - 1) / (m * k) * np.conj(T[i][1]) for i in range(3)]

    def theta(i, j):                                     # theta(T_i, T_j)
        return 1j * sum(th[p][q] * (T[i][p] * np.conj(T[j][q]) - T[j][p] * np.conj(T[i][q]))
                        for p in range(2) for q in range(2))
    f = dL[0] * theta(1, 2) - dL[1] * theta(0, 2) + dL[2] * theta(0, 1)      # (dL ^ theta)(T0, T1, T2)
    return 1j * np.einsum('i,ijk->', wr, f) * (2 * np.pi / Nphi)**2


def fourier(f, m, n):
    A, B = np.meshgrid(ang, ang, indexing='ij')
    return np.mean(f(np.exp(1j * A), np.exp(1j * B)) * np.exp(-1j * (m * A + n * B)))


def slice_coeff(u, m, k):
    """coefficient of frequency (-m, k) of W (the two potentials with the constant 1/pi, i dxi^dxibar = 2 dm)."""
    R, A, B = np.meshgrid(rho, ang, ang, indexing='ij')
    t11, t22 = u.d(0).d(1), u.d(2).d(3)
    c = np.einsum('i,ijk->', wr * rho, t11(R * np.exp(1j * A), np.exp(1j * B)) * (-0.5 / m)
                  * (R * np.exp(1j * A))**m * np.exp(-1j * k * B)) * (2 * np.pi / Nphi) / Nphi
    d = np.einsum('i,ijk->', wr * rho, t22(np.exp(1j * A), R * np.exp(1j * B)) * (-0.5 / k)
                  * (R * np.exp(-1j * B))**k * np.exp(1j * m * A)) * (2 * np.pi / Nphi) / Nphi
    return 2 / np.pi * (c + d)


def torus_coeff(u, m, k):
    """coefficient (-m, k) of formTorusTerm (Lean)."""
    A, B = np.meshgrid(ang, ang, indexing='ij')
    x1, x2 = np.exp(1j * A), np.exp(1j * B)
    a = x1 * np.conj(x2) * u.d(0).d(3)(x1, x2)
    g = a - np.conj(a)
    # V = (1/2pi^2) Re int sum conj(xi1)^m z1^m xi2^k z2bar^k/(mk) g ; frequency (-m,k) comes from the conjugate
    return 1 / (2 * np.pi**2) * 0.5 * np.conj(np.sum(np.conj(x1)**m * x2**k * g) * (2 * np.pi / Nphi)**2 / (m * k))


def examples():
    yield 'u = Re(z1 z2bar)', real(Poly({(1, 0, 0, 1): 1}))
    yield 'u = Re(z1^2 z1bar z2 z2bar^2 + (1+2i) z1^2 z2bar)', real(Poly({(2, 1, 1, 2): 1, (2, 0, 0, 1): 1 + 2j}))
    p = Poly()
    for _ in range(14):
        p[tuple(rng.integers(0, 4, 4))] = complex(*rng.normal(size=2))
    yield 'u = Re(random polynomial, 14 terms of degree <= 3 in each of z1, z1bar, z2, z2bar)', real(p)


o1, o2 = orientation('|xi2|<|xi1|'), orientation('|xi1|<|xi2|')
print('orientation of (rho, arg xi1, arg xi2) on Delta: as bd{|xi2|<|xi1|}: %+d, as bd{|xi1|<|xi2|}: %+d' % (o1, o2))
for name, u in examples():
    print('\n' + name)
    err = {}
    size = 0
    for m in range(1, 5):
        for k in range(1, 5):
            U, W, I, V = fourier(u, -m, k), slice_coeff(u, m, k), delta_coeff(u, m, k), torus_coeff(u, m, k)
            size = max(size, abs(U - W))
            for dom, o in (('bd{|xi2|<|xi1|}', o1), ('bd{|xi1|<|xi2|}', o2)):
                for s in (+1, -1):
                    r = U - W - s / (2 * np.pi**2) * 0.5 * o * I
                    err[dom, s] = max(err.get((dom, s), 0), abs(r))
            err['Lean', '+'] = max(err.get(('Lean', '+'), 0), abs(U - W - V))
            if m == k == 1:
                print('  (m,k)=(1,1): u^ - W^ = %s ; (1/2pi^2) (1/2) i int_Delta, bd{|xi2|<|xi1|} = %s'
                      % (np.round(U - W, 10), np.round(o1 * I / (4 * np.pi**2), 10)))
    print('  size of u^ - W^ : %.3g' % size)
    for key, v in err.items():
        print('  Delta = %-16s sign %s : max residual %.2e  %s' % (key[0], {1: '+', -1: '-'}.get(key[1], key[1]), v,
                                                                   'RIGHT' if v < 1e-9 else 'wrong'))
