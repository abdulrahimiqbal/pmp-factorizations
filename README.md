# Rook-Placement Factorizations of Affine Groups, Jacobi-Sum Thresholds, and Universal $(p, m, p)$-Factorizations for Sylow Subgroups of Order $p^2$

Machine-checked Lean 4 formalization (`v4.36.0` / Mathlib `v4.36.0`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) advancing the open problems on $(p, m, p)$-factorizations of finite groups (Kourovka Notebook Problem 19.35; Kabenyuk, Dec 2026, `arXiv:2612.34398`).

## Main Results

1. **Index-2 Rook-Placement Factorization Theorem (`PmpFactorizations/RookPlacement.lean`):**
   For any prime $p$ and subgroup $T \le \mathrm{GL}_2(\mathbb{F}_p)$ admitting an index-$2$ non-transitive subgroup $S \le T$, any $p$-rook placement in the signed coordinate orbit $\Phi(T) \subseteq \mathbb{F}_p \times \mathbb{F}_p$ produces an explicit exact subgroup-anchored $(p, |T|, p)$-factorization $\mathbb{F}_p^2 \rtimes T = H \cdot B \cdot C$ with $H \le \mathbb{F}_p^2$ of order $p$.

2. **Full Affine Frobenius & Shared-Orbit Norm Theorem (`PmpFactorizations/FullAffine.lean`):**
   - For **every** odd prime $p$, both $\mathbb{F}_{p^2} \rtimes \mathbb{F}_{p^2}^\times$ and its dihedral-projective twin admit explicit closed-form $(p, p^2 - 1, p)$-factorizations via the derangement $\sigma(x) = x + 1$.
   - For every subgroup $H_N \le \mathbb{F}_p^\times$ containing a non-square, the cyclic-type norm subgroup $T_{\mathrm{cyc}}(H_N)$ and dihedral-projective subgroup $T_{\mathrm{dih}}(H_N)$ share the exact same signed norm orbit $\Phi(T) = \{(x, y) : Q(x, y) \in H_N\}$.

3. **Explicit 4-Line Coset-Scaling Bijection & Elementary Jacobi-Sum Threshold (`PmpFactorizations/JacobiCoset.lean`):**
   - Self-contained 5-line bijection proof of $\|J(\psi, \chi)\|^2 = p$ (no external Gauss-sum or Weil-theorem axioms).
   - For every odd index $d \ge 1$ and every prime $p \equiv 1 \pmod{4d}$ with $p - 1 > 2(d - 1) + 2(d - 1)^2 \sqrt{p}$, both $\mathbb{F}_{p^2} \rtimes T_{\mathrm{cyc}}(H_d)$ and $\mathbb{F}_{p^2} \rtimes T_{\mathrm{dih}}(H_d)$ admit explicit subgroup-anchored $(p, (p^2-1)/d, p)$-factorizations.

4. **Complete Index-3, Fermat, Proth-3, Proth-5, $Q_{16}$, and 10 New Sylow-$p^2$ Primes (`PmpFactorizations/CertifiedPrimes.lean`):**
   - Complete zero-exception resolution for **all** primes $p \equiv 1 \pmod{12}$ at index $d = 3$ (combining $p \ge 74$ with certified rook placements for $p \in \{13, 37, 61, 73\}$).
   - Complete closure for **all** Fermat primes $2^a + 1$, **all** Proth-3 primes $3 \cdot 2^a + 1$, and **all** Proth-5 primes $5 \cdot 2^a + 1$ ($a \ge 2$).
   - Certified factorizations for 10 new Sylow-$p^2$ primes $p \in \{13, 17, 41, 53, 73, 89, 97, 113, 137, 193\}$ (including every prime $p \equiv 1 \pmod 8$ up to $200$), plus search-free certified factorizations of $\mathbb{F}_7^2 \rtimes Q_{16}$ (Kabenyuk 2021, §8 Question #1) and $\mathbb{F}_7^2 \rtimes C_{16}$.

5. **Double-Coset & Quotient Lifting (`PmpFactorizations/Lifting.lean`) and Problem 1 Obstruction (`PmpFactorizations/Obstructions.lean`):**
   - Full formalization of Kabenyuk's double-coset lifting lemma, quotient pullback lemma, and non-conjugate subgroup factorization.
   - Pure-$\mathbb{N}$ Cauchy–Schwarz proof that $\alpha(\mathrm{Paley}(125)) \le 11 < 25$, proving no $(25, 31, 5)$-factorization of $G(\mathbb{F}_{125}, C_{31})$ with $C \subseteq V$ can have $A$ in a single coset of $V$.

## Independent Verification

```bash
python3 certificates/verify_all.py
lake build PmpFactorizations && lake env lean CheckAxioms.lean
```
