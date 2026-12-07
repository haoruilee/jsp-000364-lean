# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000364**
(Erdős Problem #449: refutation of the conjecture that $r(n) < \varepsilon \tau(n)$ for almost all
$n$, and proof that $\{n \in \mathbb{N} : r(n) > K \tau(n)\}$ has positive lower asymptotic density
for every real constant $K$).

## Upstream Lean Libraries & Verification Tooling (Pinned via Lake)

1. **`google-deepmind/formal-papers` (`FormalPapers`)**
   - URL: https://github.com/google-deepmind/formal-papers
   - Commit: `91adefe6461210c45db016e24d90cbff62062886`
   - License: Apache License 2.0 (Copyright 2026 Google LLC)
   - Provides the pinned `v4.36.0` Lake environment and `axioms` / `module-system` verification
     executables.

2. **`TauCetiProject/TauCeti`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/TauCetiProject/TauCeti
   - Revision: `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`)
   - License: Apache License 2.0
   - Used in `JSP000364/ShortIntervalPrimes.lean` for the unconditional Prime Number Theorem over
     $\mathbb{Q}$ (`TauCeti.primeCount_univ_isEquivalent_div_log` and
     `TauCeti.primeSummatory_rat_eq_sum_primesLE`).

3. **`leanprover-community/mathlib4`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjecturesForMathlib/Data/Set/Density.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0 (Copyright 2025–2026 The Formal Conjectures Authors)
  - Used as the reference specification for `Set.partialDensity`, `Set.lowerDensity`,
    `Set.upperDensity`, `Set.HasDensity`, and `Set.HasPosDensity`.

## Mathematical Sources Credited

- **Richard R. Hall and Gérald Tenenbaum**, *Divisors*, Cambridge Tracts in Mathematics, Vol. 90,
  Cambridge University Press (1988), Section 4.6 (`[HaTe88]`,
  https://doi.org/10.1017/CBO9780511566004).
- **Kevin Ford**, commentary recorded at [erdosproblems.com/449](https://www.erdosproblems.com/449)
  observing the Cauchy–Schwarz link with dyadic divisor blocks and the positive-density
  unboundedness of $r(n) / \tau(n)$.
- **Paul Erdős and Ronald L. Graham**, *Old and new problems and results in combinatorial number
  theory*, Monographies de L'Enseignement Mathématique, Vol. 28 (1980), p. 89 (`[ErGr80]`).
