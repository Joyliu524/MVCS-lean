"""Numerical sanity check of Section 5.1 of the report (Prop. 2.1 optimal-value shift).

Labels in the printout use the draft numbering: "(3)" = MVCS problem (5) of the paper,
"(4)" = reformulated problem (6). Expected: inf(6) - inf(5) = k - k log k.
Run: python3 numeric_check_prop21.py   (needs numpy, scipy; seeds are fixed)
"""
import numpy as np
from scipy.optimize import minimize

def sigma_r(vals, r):
    return np.sort(vals)[::-1][r-1]

# ---- k=1, n=2, r=1, y=(0,1), norm |.| ----
y = np.array([0.0, 1.0])
# (3): for each mu, best M = 1/max|y_i-mu| (must cover n-r+1 = 2 points)
mus = np.linspace(-1, 2, 300001)
inf3 = np.min(-np.log(1.0/np.max(np.abs(y[None,:]-mus[:,None]), axis=1)))
# (4): min -log lam + sigma_1{|lam*y_i+eta|}
def J1(p):
    lam = np.exp(p[0]); eta = p[1]
    return -np.log(lam) + sigma_r(np.abs(lam*y+eta), 1)
best4 = min((minimize(J1, x0, method='Nelder-Mead', options={'xatol':1e-12,'fatol':1e-12,'maxiter':20000}) for x0 in np.random.default_rng(0).normal(size=(30,2))), key=lambda r: r.fun)
print("k=1: inf(3) =", inf3, " (-log2 =", -np.log(2), ")")
print("k=1: inf(4) =", best4.fun, " (1-log2 =", 1-np.log(2), ") at lam,eta =", np.exp(best4.x[0]), best4.x[1])
print("k=1: diff =", best4.fun - inf3, " c_1 =", 1 - 1*np.log(1))

# ---- k=2, random points, Euclidean norm, r=2 ----
rng = np.random.default_rng(1)
k, n, r = 2, 7, 2
Y = rng.normal(size=(n, k))
def unpack(p):
    L = np.array([[np.exp(p[0]), 0.0], [p[1], np.exp(p[2])]])
    return L @ L.T, p[3:5]
def obj4(p):
    Lam, eta = unpack(p)
    return -np.log(np.linalg.det(Lam)) + sigma_r(np.linalg.norm(Y @ Lam.T + eta, axis=1), r)
def obj8(p):  # -log det Lam + k log sigma_r  (= inf of (3) after optimising nu)
    Lam, eta = unpack(p)
    return -np.log(np.linalg.det(Lam)) + k*np.log(sigma_r(np.linalg.norm(Y @ Lam.T + eta, axis=1), r))
def best(f):
    return min((minimize(f, x0, method='Nelder-Mead', options={'xatol':1e-10,'fatol':1e-12,'maxiter':40000}) for x0 in rng.normal(size=(200,5))), key=lambda r: r.fun)
b4, b8 = best(obj4), best(obj8)
Lam4, _ = unpack(b4.x)
print("k=2: inf(4) ~", b4.fun, " inf(3) ~", b8.fun, " diff ~", b4.fun - b8.fun, " c_2 =", 2 - 2*np.log(2))
print("k=2: sigma_r at (4)-minimiser ~", sigma_r(np.linalg.norm(Y @ Lam4.T + unpack(b4.x)[1], axis=1), r), "(should be k=2)")
