# JSP-000364 (Erdős Problem #449) — Lean 4 Formalization

Complete, `sorry`-free, standard-axioms-only Lean 4 (`v4.36.0`) formalization resolving
**JSP-000364** ([Erdős Problem #449](https://www.erdosproblems.com/449)):

> Let $r(n)$ count the pairs of divisors $(d_1, d_2)$ of $n$ such that $d_1 < d_2 < 2 d_1$, and let
> $\tau(n)$ denote the number of divisors of $n$. Is it true that, for every $\varepsilon > 0$,
> $r(n) < \varepsilon \tau(n)$ for almost all $n$?

The answer is **no** (R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90,
1988, Section 4.6 `[HaTe88]`; K. Ford): in fact, for **every** real constant $K$, the set of
positive integers $n$ satisfying $r(n) > K \tau(n)$ has strictly positive lower asymptotic density
(and contains an explicit coprime-multiple set of strictly positive natural asymptotic density).

## Main Theorems

Natural asymptotic density predicates `Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`,
`Set.HasDensity`, and `Set.HasPosDensity` in `JSP000364/Defs.lean` match
`FormalConjecturesForMathlib.Data.Set.Density` (`google-deepmind/formal-conjectures`)
definitionally (`rfl`).

All target theorems are proved in `JSP000364/Main.lean` and re-exported in the `Erdos449` and
`JSP000364` namespaces:

1. **`Erdos449.erdos_449`** / **`JSP000364.erdos_449`** (complete negative resolution of Erdős #449):
   ```lean
   theorem erdos_449 :
       ¬ (∀ ε : ℝ, 0 < ε →
           ({n : ℕ | (r n : ℝ) < ε * (n.divisors.card : ℝ)}).HasDensity 1)
   ```
2. **`Erdos449.erdos_449.variants.positive_density`** /
   **`JSP000364.lowerDensity_closeDivisorPairCount_gt_pos`** (`[HaTe88, §4.6]`, Ford):
   ```lean
   theorem erdos_449.variants.positive_density (K : ℝ) :
       0 < ({n : ℕ | K * (n.divisors.card : ℝ) < (r n : ℝ)}).lowerDensity
   ```
3. **`JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt`**:
   for every $K \in \mathbb{R}$, exhibits an explicit set $S \subseteq \mathbb{N}$ of strictly
   positive natural asymptotic density $\varphi(M)/M^2 > 0$ such that every $n \in S$ satisfies
   $0 < n$ and $K \tau(n) < r(n)$.
4. **`JSP000364.erdos_449_symmetric`** and **`JSP000364.lowerDensity_symmCloseDivisorPairCount_gt_pos`**:
   corresponding refutation and arbitrary-multiplier positive lower density under the symmetric
   distinct within-factor-two divisor-pair count $d_1 \ne d_2 \wedge d_1 < 2 d_2 \wedge d_2 < 2 d_1$
   ($= 2 r(n)$).
5. **`JSP000364.divisorCount_sq_le_occupiedDyadicBlockCount_mul`**:
   Ford's finite Cauchy–Schwarz concentration inequality
   $\tau(n)^2 \le \tau_2^+(n) \cdot (2 r(n) + \tau(n))$ linking close divisor pairs to occupied
   dyadic divisor blocks.

All theorems depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, zero `@[megatheorem]`
assumptions, and zero `native_decide` / `Lean.ofReduceBool` trust extensions.

## Architecture

| Module | Contents |
| --- | --- |
| `JSP000364/Defs.lean` | Natural asymptotic density (`Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`, `Set.HasDensity`, `Set.HasPosDensity`) matching `FormalConjecturesForMathlib` (`rfl`); `divisorCount` ($\tau(n)$), `closeDivisorPairs`, `closeDivisorPairCount` ($r(n)$), `symmCloseDivisorPairCount` ($2 r(n)$); coprime supermultiplicativity `closeDivisorPairCount_mul_ge_of_coprime` ($r(M)\tau(m) \le r(Mm)$); and Ford's dyadic Cauchy–Schwarz bound `divisorCount_sq_le_occupiedDyadicBlockCount_mul`. |
| `JSP000364/ShortIntervalPrimes.lean` | Unconditional Prime Number Theorem over $\mathbb{Q}$ from `TauCeti` (`primeCount_univ_isEquivalent_div_log` + `primeSummatory_rat_eq_sum_primesLE`); short-interval prime clusters of cardinality $2s$ in $(B, 2^{1/s} B)$; squarefree divisor bijection `P.powerset ↔ M.divisors`; and clustered-prime witness `exists_closeDivisorPairCount_gt_mul` ($\forall K,\; \exists M \ge 2,\; K \tau(M) < r(M)$). |
| `JSP000364/CoprimeMultiplesDensity.lean` | Exact positive natural asymptotic density `hasDensity_coprimeMultiples` ($\varphi(M) / M^2 > 0$) for $S_M = \{n \in \mathbb{N} : M \mid n \wedge \gcd(n / M, M) = 1\}$; lower-density monotonicity `le_lowerDensity_of_subset_of_hasDensity`; and density-$1$ exclusion `not_hasDensity_one_of_disjoint_posDensity`. |
| `JSP000364/Main.lean` | Positive-density unboundedness and complete refutation of Erdős Problem #449 under both ordered (`Erdos449.erdos_449`, `Erdos449.erdos_449.variants.positive_density`, `JSP000364.erdos_449`) and symmetric (`JSP000364.erdos_449_symmetric`) divisor-pair conventions. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`).
- Pinned dependencies in `lakefile.toml` and `lake-manifest.json`: `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### Fast Build (with upstream prebuilt caches)
```bash
lake exe cache get
lake build
```
To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Axiom, Linter & Semantic-Bridge Verification
```bash
lake exe axioms --root JSP000364
lake exe runLinter --no-build JSP000364.Defs JSP000364.ShortIntervalPrimes JSP000364.CoprimeMultiplesDensity JSP000364.Main JSP000364
lake exe module-system JSP000364
lake env lean --trust=0 JSP000364.lean
lake env lean --trust=0 verification/SemanticBridge.lean
lake env lean --stdin <<'EOF'
import JSP000364
#check @Erdos449.erdos_449
#check @Erdos449.erdos_449.variants.positive_density
#check @JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt
#print axioms Erdos449.erdos_449
#print axioms Erdos449.erdos_449.variants.positive_density
#print axioms JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt
EOF
```

## License & Attribution
- **Mathematical solvers**: Richard R. Hall and Gérald Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90, Cambridge University Press (1988), Section 4.6 (`[HaTe88]`); Kevin Ford (commentary on [erdosproblems.com/449](https://www.erdosproblems.com/449)).
- **Lean 4 formalization**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party dependency notices are recorded in `THIRD_PARTY.md`.
