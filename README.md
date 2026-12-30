# Erdős Problem 1134: Zero Lower Density of Klarner's Seed-One Orbit (Lean 4 Formalization)

## 1. Overview & Motivation

Let $A = \operatorname{klarnerOrbit}(1) \subseteq \mathbb{N}$ be the smallest set of natural numbers containing $1$ and closed under the three affine operations
$$x \mapsto 2x, \qquad x \mapsto 3x + 2, \qquad x \mapsto 6x + 3.$$
This set (OEIS [A005658](https://oeis.org/A005658)) was studied by Klarner and Rado (1974), popularized by Richard K. Guy (1982, 2004) and Jeffrey C. Lagarias (2016), and appears as the seed-$1$ variant `Erdos1134.erdos_1134.variants.klarner_seed_one` of Erdős Problem #1134 in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/1134.lean).

In November 2026, Alexander Kalmynin (`arXiv:2611.22034`) proved that Klarner's sequences have density $0$. This repository provides a self-contained, zero-`sorry`, zero-`native_decide` Lean 4 formalization of the seed-$1$ lower-density theorem
$$\neg \bigl(0 < \underline{d}(\operatorname{klarnerOrbit}(1))\bigr),$$
using an elementary finitary adaptation of Kalmynin's method that completely avoids Banach limits, profinite groups $\mathbb{Z}_P$, Haar measure, and Radon–Nikodym derivatives.

## 2. Main Results & Theorem Inventory

| Lean Declaration | Mathematical Statement | Upstream Alignment | Status |
|---|---|---|---|
| `Erdos1134.erdos_1134.variants.klarner_seed_one` | `¬ 0 < (klarnerOrbit 1).lowerDensity` | **EXACT** (`FormalConjectures/ErdosProblems/1134.lean` @ `ba190105510be0f8ea0f163fc16bb97bf9b67be1`) | Proved (0 `sorry`, standard axioms only) |

Key supporting helper definitions and lemmas in `Solution.lean` (under `private` namespace `KlarnerProof`):
- `Word`, `evalWordNat`, `evalWordQ`, `slope`, `shift`, `n2`, `m3`: affine semigroup words over $R(x)=2x$, $S(x)=3x+2$, $T(x)=6x+3$, with closed-form `evalWordQ_eq` ($w(x) = 2^{n_2(w)} 3^{m_3(w)} x + \operatorname{shift}(w)$).
- `exists_word_zero` & `exists_nice_reduced`: for every $m \ge 3$ and $h \in (3^m/2, 3^m)$ with $3 \nmid h$, constructs an explicit reduced word ending in $R$ sending $-h/3^m \in (-1, 0)$ to $0$, yielding $2^{n_2(u)} \mid \operatorname{shift}(u)$.
- `exists_large_nice_set`: lifts a finite collection of reduced words to a uniform $2$-adic exponent $n$, producing a finite set $W$ of words ending in $R$ with $n_2(w) = n$, $2^n \mid \operatorname{shift}(w)$, and $\sum_{w \in W} 3^{-m_3(w)} \ge M/4$.
- `WordTree`, `treeOfPrefixFree`, `klarnerOrbit_cover`, `sum_inv_slope_leaves`: builds a complete prefix-free ternary word tree containing $W$ whose leaves satisfy $\sum_{w \in L(t)} \operatorname{slope}(w)^{-1} = 1$ and partition the orbit of $1$ up to a finite internal-node remainder.
- `counting_tree_bound`: bounds $\alpha(X) = |A \cap [0, X)| / X$ by $2^{-n} + K/X + \sum_{w \in L(t) \setminus W} \operatorname{slope}(w)^{-1} \alpha(\lfloor X / \operatorname{slope}(w) \rfloor)$, absorbing every nice-word branch $w \in W$ into the single residue class $2^n \mathbb{N}$.
- `telescoping_div_bound` & `harmonic_unbounded`: logarithmic telescoping $\sum_{X = X_1}^{X_2} (\alpha(\lfloor X/a \rfloor) - \alpha(X))/X \le X_1$ combined with the divergence of $\sum 1/X$, yielding the contradiction to $\underline{d}(A) > 0$.

## 3. Repository Structure

```text
.
├── Challenge.lean                      # Verbatim upstream problem statement & definitions (retains sorry)
├── Solution.lean                       # Complete self-contained Lean 4 proof (0 sorry, 0 custom axioms)
├── comparator.json                     # Palomar comparator configuration (6-key whitelist)
├── formalization.yaml                  # Machine-readable metadata (v0.4)
├── lakefile.toml                       # Lake project configuration
├── lean-toolchain                      # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── lake-manifest.json                  # Pinned Mathlib revision (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
├── LICENSE                             # Apache-2.0 license
├── README.md                           # Project documentation (this file)
└── .github/workflows/palomar-preflight.yml  # Official Palomar Preflight verification workflow
```

## 4. Upstream Statement Alignment

- **Upstream repository**: `google-deepmind/formal-conjectures`
- **Upstream file**: [`FormalConjectures/ErdosProblems/1134.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/1134.lean)
- **Pinned upstream commit**: `ba190105510be0f8ea0f163fc16bb97bf9b67be1`
- **Alignment status**: **EXACT** — `Challenge.lean` reproduces `Set.partialDensity`, `Set.lowerDensity`, `klarnerOrbit`, and `Erdos1134.erdos_1134.variants.klarner_seed_one` verbatim from upstream (with `Set.partialDensity` and `Set.lowerDensity` matching `FormalConjecturesForMathlib/Data/Set/Density.lean`). `Solution.lean` does not import `Challenge` and proves the exact same declaration type in namespace `Erdos1134`.

## 5. Mathematical Proof Architecture

Assume for contradiction that $\underline{d}(A) > 0$. Set $d = \underline{d}(A)/2 > 0$, so $\alpha(X) = |A \cap [0, X)| / X \ge d$ for all $X \ge X_0$.

1. **Rational orbits on $[-1, 0]$ (`exists_word_zero`)**: Consider the three maps $R(x) = 2x$, $S(x) = 3x + 2$, and $T(x) = 6x + 3$ on $\mathbb{Q}$. Every $x \in [-1, 0)$ satisfies $R(x) \in [-1, 0]$ if $x \ge -1/2$, $T(x) \in [-1, 0]$ if $x \in [-2/3, -1/2]$, and $S(x) \in [-1, 0]$ if $x \in [-1, -2/3]$. For any rational $-h/3^m \in (-1, 0)$ with $3 \nmid h$, applying $S$ or $T$ strictly decreases the $3$-adic denominator exponent $m$, while applying $R$ preserves $m$ and doubles $h$ until $x < -1/2$. By well-founded induction on $(m, 3^m - h)$, every such rational reaches $0$ via an explicit word $w$ with $m_3(w) = m$.
2. **Nice reduced words (`exists_nice_reduced`)**: For each $m \ge 3$ and $h \in (3^m/2, 3^m)$ with $3 \nmid h$, the point $-2h/3^m \in (-2, -1)$ satisfies $S(-2h/3^m) \in (-4, -1)$, whereas we apply $R$ first to $-h/3^m$ after stripping leading $R$'s from the word reaching $0$ from $-2h/3^m$ (using the identity $w(-h/3^m) = 0 \implies 2^{n_2(w)} \cdot 3^m \cdot (-h/3^m) + \operatorname{shift}(w) = 0 \implies \operatorname{shift}(w) = 2^{n_2(w)} h$). This produces a word $u$ starting with $S$ or $T$, ending with $R$, having $m_3(u) = m$, and satisfying $2^{n_2(u)} \mid \operatorname{shift}(u)$.
3. **Uniform lifting (`exists_large_nice_set`)**: Choose $M \in \mathbb{N}$ with $M > 8/d$. Over all pairs $(m, h)$ with $3 \le m < 3 + M$ and $h \in (3^m/2, 3^m)$, $3 \nmid h$, there are at least $3^m/4$ valid integers $h$ per level $m$. Prepending $R^{n - n_2(u)}$ for a uniform $n = \max n_2(u)$ preserves $m_3$, preserves the trailing $R$, preserves injectivity, and yields a prefix-free set $W$ of words with $n_2(w) = n$, $2^n \mid \operatorname{shift}(w)$, and
   $$\sum_{w \in W} \frac{1}{3^{m_3(w)}} \ge \frac{M}{4}, \qquad \text{hence} \qquad \sum_{w \in W} \frac{1}{\operatorname{slope}(w)} \ge \frac{M}{4 \cdot 2^n} > \frac{2}{d \cdot 2^n}.$$
4. **Complete prefix-free tree decomposition (`treeOfPrefixFree`, `counting_tree_bound`)**: Embed $W$ into a finite complete ternary word tree $t$ whose leaves $L(t)$ satisfy $\sum_{w \in L(t)} \operatorname{slope}(w)^{-1} = 1$. Every element of $A$ is either an internal-node image of $1$ or lies in $w(A)$ for some leaf $w \in L(t)$. Every element of $w(A)$ for $w \in W$ is divisible by $2^n$ (since $2^n \mid \operatorname{slope}(w)$ and $2^n \mid \operatorname{shift}(w)$), so all $W$-branches together contribute at most $\lfloor X/2^n \rfloor + 1$ elements to $A \cap [0, X)$. For $X \ge X_1 = \max(2, S_{\max} X_0, S_{\max})$,
   $$\alpha(X) \le \frac{1}{2^n} + \frac{K}{X} + \sum_{w \in L(t) \setminus W} \frac{\alpha(\lfloor X/\operatorname{slope}(w)\rfloor)}{\operatorname{slope}(w)},$$
   while $\sum_{w \in W} \operatorname{slope}(w)^{-1} \alpha(\lfloor X/\operatorname{slope}(w)\rfloor) \ge d \sum_{w \in W} \operatorname{slope}(w)^{-1} \ge 2/2^n$. Subtracting yields
   $$\frac{1}{2^n} \le \frac{K}{X} + \sum_{w \in L(t)} \frac{1}{\operatorname{slope}(w)}\bigl(\alpha(\lfloor X/\operatorname{slope}(w)\rfloor) - \alpha(X)\bigr).$$
5. **Logarithmic telescoping (`telescoping_div_bound`, `harmonic_unbounded`)**: Dividing by $X$ and summing over $X \in [X_1, X_2]$, each leaf term telescopes to at most $X_1$, and $\sum_{X=X_1}^{X_2} K/X^2 \le 2K$. Thus
   $$\frac{1}{2^n} \sum_{X = X_1}^{X_2} \frac{1}{X} \le 2K + X_1$$
   for all $X_2 \ge X_1$, contradicting the divergence of the harmonic series.

## 6. Build & Verification Instructions

### Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.36.0` (managed automatically by `elan`)
- Mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

### Build and Axiom Check

```bash
lake build Challenge Solution
lake env lean --stdin << 'EOF'
import Solution
#print axioms Erdos1134.erdos_1134.variants.klarner_seed_one
EOF
```

Expected axiom output:
```text
'Erdos1134.erdos_1134.variants.klarner_seed_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Verification Status & Axiom Audit

- **Sorry count (`Solution.lean`)**: `0` (`Challenge.lean` intentionally retains `sorry` for Palomar comparator verification)
- **Axioms used**: `[propext, Classical.choice, Quot.sound]` only (no `Lean.ofReduceBool`, no `native_decide`, no custom axioms)
- **Build check**: `lake build Challenge Solution` completes with 0 errors and 0 proof warnings
- **Automated Preflight**: Verified via Official Palomar Preflight (`.github/workflows/palomar-preflight.yml`, `PalomarRegistry/PalomarSubmission@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`)

## 8. Prior Art & Scope Distinction

Other statements in `FormalConjectures/ErdosProblems/1134.lean` have existing Lean 4 formalizations:
- `Erdos1134.erdos_1134` and `Erdos1134.erdos_1134.variants.sublinear` (the $\{2x+1, 3x+1, 6x+1\}$ semigroup) were formalized in `plby/lean-proofs` (`8822f7ddef30fadbd92e1c6ab4ed897af356af5e`).
- `Erdos1134.erdos_1134.variants.klarner` (seed $0$, i.e., `klarnerOrbit 0`) was formalized in `KitaKen1/erdos-1134-lean` (`57042c7e43ae71cd7008e461cf3b9d81b8d8a20f`).

The present repository formalizes `Erdos1134.erdos_1134.variants.klarner_seed_one` (seed $1$, `klarnerOrbit 1`), which is mathematically distinct from `klarnerOrbit 0` (for example, $3 \in \operatorname{klarnerOrbit}(0) \setminus \operatorname{klarnerOrbit}(1)$ while $5 \in \operatorname{klarnerOrbit}(1) \setminus \operatorname{klarnerOrbit}(0)$).

## 9. References

1. Alexander Kalmynin, *Klarner's sequences have density 0*, `arXiv:2611.22034` (2026), Theorems 3 and 4. https://arxiv.org/abs/2611.22034
2. Jeffrey C. Lagarias, *Erdős, Klarner, and the $3x+1$ problem*, American Mathematical Monthly **123** (2016), no. 8, 753–776.
3. Jeffrey C. Lagarias, *The $3x+1$ Problem: An Overview*, https://arxiv.org/pdf/2111.02635#page=4.
4. Richard K. Guy, *Letter to N. J. A. Sloane* (1982), https://oeis.org/A005658/a005658.pdf#page=2 (OEIS A005658), and *Unsolved Problems in Number Theory* (3rd ed., Springer, 2004).
5. David A. Klarner and Richard Rado, *Arithmetic properties of certain recursively defined sets*, Pacific Journal of Mathematics **53** (1974), no. 2, 445–463.
6. Google DeepMind, *Formal Conjectures* (`FormalConjectures/ErdosProblems/1134.lean`, commit `ba190105510be0f8ea0f163fc16bb97bf9b67be1`), https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/1134.lean.

## 10. Attribution & AI Disclosure

- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) / [`dumbjack`](https://github.com/dumbjack)
- **AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License

This project is licensed under the **Apache License 2.0** — see the [LICENSE](LICENSE) file for details.
