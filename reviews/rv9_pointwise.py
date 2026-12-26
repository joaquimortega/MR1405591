#!/usr/bin/env python3
"""rv9: direct quadrature (no series) at points of the torus.
u = Re(z1 z2bar): theta11 = theta22 = 0, theta12 = 1/2, W = 0, so the formula must give v = Re(z1 z2bar).
(1) formTorusTerm of the Lean file;  (2) (1/2pi^2) Re{ i int_Delta d(L ^ theta) } over Delta, parametrized by
(rho, a, b) in this order (= the boundary of {|xi2|<|xi1|});  (3) the volume integral of p. 338 before (16),
-(1/2pi^2) Re{ i int_{D^2} dxi1/(z1-xi1) ^ dxi2bar/(z2bar-xi2bar) ^ theta };  (4) homotopy form of M16 2.1 (sympy)."""
import numpy as np
import sympy as sp
N = 1500
t = 2 * np.pi * (np.arange(N) + 0.5) / N
A, B = np.meshgrid(t, t, indexing='ij')
h = (2 * np.pi / N)**2
for al, be in [(0.0, 0.0), (0.7, 2.1), (3.0, -1.3)]:
    z1, z2 = np.exp(1j * al), np.exp(1j * be)
    x1, x2 = np.exp(1j * A), np.exp(1j * B)
    a = x1 * np.conj(x2) / 2
    V = (np.sum(np.log(1 - np.conj(x1) * z1) * np.log(1 - x2 * np.conj(z2)) * (a - np.conj(a))) * h).real / (2 * np.pi**2)
    # (2): dL ^ theta on (d_rho, d_a, d_b); theta = (i/2)(dxi1^dxi2bar + dxi2^dxi1bar)
    M, R = 360, 160
    s = 2 * np.pi * (np.arange(M) + 0.5) / M
    g, w = np.polynomial.legendre.leggauss(R); r = (g + 1) / 2; w = w / 2
    P, C, D = np.meshgrid(r, s, s, indexing='ij')
    y1, y2 = P * np.exp(1j * C), P * np.exp(1j * D)
    l1, l2 = np.log(1 - y1 * np.conj(z1)), np.log(1 - np.conj(y2) * z2)
    d1, d2 = -np.conj(z1) / (1 - y1 * np.conj(z1)), -z2 / (1 - np.conj(y2) * z2)
    T1, T2 = [y1 / P, 1j * y1, 0], [y2 / P, 0, 1j * y2]
    dL = [d1 * l2 * T1[i] + l1 * d2 * np.conj(T2[i]) for i in range(3)]
    th = lambda i, j: 0.5j * (T1[i] * np.conj(T2[j]) - T1[j] * np.conj(T2[i]) + T2[i] * np.conj(T1[j]) - T2[j] * np.conj(T1[i]))
    f = dL[0] * th(1, 2) - dL[1] * th(0, 2) + dL[2] * th(0, 1)
    I = 1j * np.einsum('i,ijk->', w, f) * (2 * np.pi / M)**2
    # (3): dxi1 ^ dxi2bar ^ theta = 2i dV; int_D dm/(z - xi) = pi/z on |z| = 1
    vol = -(1j * 2j * (np.pi / z1) * (np.pi / np.conj(z2))).real / (2 * np.pi**2)
    print('z = (e^{%.1fi}, e^{%.1fi}):  u = %+.5f   Lean torus term %+.5f   +Delta-term %+.5f   volume formula %+.5f'
          % (al, be, (z1 * np.conj(z2)).real, V, I.real / (2 * np.pi**2), vol))

z = sp.symbols('z1 z2'); c = sp.symbols('c1 c2'); T = sp.symbols('t', positive=True)
u = z[0]**2*c[1] + c[0]**2*z[1] + 3*z[0]*c[0]*z[1]*c[1] + sp.I*z[0]**2*c[0]*c[1]**3 - sp.I*c[0]**2*z[0]*z[1]**3
th = [[sp.diff(u, z[j], c[k]) for k in range(2)] for j in range(2)]
sc = {v: T*v for v in z + c}
ak = [sp.integrate(sp.expand(T*sum(z[j]*th[j][k].subs(sc, simultaneous=True) for j in range(2))), (T, 0, 1)) for k in range(2)]
conj = lambda e: sp.conjugate(e).subs({sp.conjugate(z[0]): c[0], sp.conjugate(z[1]): c[1], sp.conjugate(c[0]): z[0], sp.conjugate(c[1]): z[1]}, simultaneous=True)
print('M16 2.1: d_j a_k + conj(d_k a_j) - theta_jk =', [[sp.simplify(sp.expand(sp.diff(ak[k], z[j]) + conj(sp.diff(ak[j], z[k])) - th[j][k])) for k in range(2)] for j in range(2)],
      '; dbar_1 a_2 - dbar_2 a_1 =', sp.simplify(sp.diff(ak[1], c[0]) - sp.diff(ak[0], c[1])))
