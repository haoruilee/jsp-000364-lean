# Pre-Submission `lean-verify` Report — JSP-000364 (Erdős Problem #449)

## Verdict

**Verification passed.**

At proof commit **`c3394198e3e713d26414ed6ffff0c052b638210e`** (`https://github.com/haoruilee/jsp-000364-lean`, branch `main`), the Lean 4 (`v4.36.0`) formalization completely resolves **JSP-000364** ([Erdős Problem #449](https://www.erdosproblems.com/449)):
1. **Erdős's original problem (`[ErGr80, p. 89]`)**: `Erdos449.erdos_449` / `JSP000364.erdos_449` — it is **false** that for every $\varepsilon > 0$, the set of integers $n$ satisfying $r(n) < \varepsilon \tau(n)$ has natural asymptotic density $1$, where $r(n)$ counts ordered pairs $(d_1, d_2)$ of divisors of $n$ with $d_1 < d_2 < 2 d_1$ and $\tau(n)$ is the number of divisors of $n$.
2. **Hall–Tenenbaum (`[HaTe88, Section 4.6]`) & Ford arbitrary-multiplier positive-density theorem**: `Erdos449.erdos_449.variants.positive_density` / `JSP000364.lowerDensity_closeDivisorPairCount_gt_pos` and `JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt` — for **every** real constant $K$, the set $\{n \in \mathbb{N} : K \tau(n) < r(n)\}$ has strictly positive lower asymptotic density and contains an explicit coprime-multiple subset of strictly positive natural asymptotic density $\varphi(M)/M^2 > 0$.
3. **Symmetric divisor-pair convention & Ford's Cauchy–Schwarz concentration inequality**: `JSP000364.erdos_449_symmetric`, `JSP000364.lowerDensity_symmCloseDivisorPairCount_gt_pos`, and `JSP000364.divisorCount_sq_le_occupiedDyadicBlockCount_mul` ($\tau(n)^2 \le \tau_2^+(n) \cdot (2 r(n) + \tau(n))$).

All modules build cleanly without modification (`lake exe cache get && lake build`), pass `--trust=0` elaboration/import checking, pass `lake exe axioms --root JSP000364` (5 local modules, 145 local declarations, and 11,431 dependency modules audited with 0 duplicate declarations and 0 megatheorems), pass all 19 Mathlib linters (`lake exe runLinter --no-build` across `JSP000364.Defs`, `JSP000364.ShortIntervalPrimes`, `JSP000364.CoprimeMultiplesDensity`, `JSP000364.Main`, and `JSP000364`, checking 321 declarations) and `lake exe module-system JSP000364`, pass the `skills/lean-verify/scripts/audit.py` target-scoped check from `TheJustinSunPrize/awards`, pass the standalone `Mathlib`-only semantic bridge `verification/SemanticBridge.lean`, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `c3394198e3e713d26414ed6ffff0c052b638210e` add only `verification/` documentation and semantic-bridge checks; every proof file `JSP000364.lean` and `JSP000364/*.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remain bit-for-bit identical to proof commit `c3394198e3e713d26414ed6ffff0c052b638210e`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000364` asks: *"What proportion of an integer's divisors can be paired with divisors of comparable size?"* ([Erdős Problem #449](https://www.erdosproblems.com/449): whether $r(n) < \varepsilon \tau(n)$ for almost all $n$ for every $\varepsilon > 0$) and cites `[HaTe88] Divisors — (1988), xvi+167` in `Publication details`.
   - `Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`, `Set.HasDensity`, and `Set.HasPosDensity` in `JSP000364/Defs.lean` match `FormalConjecturesForMathlib/Data/Set/Density.lean` (`google-deepmind/formal-conjectures`) definitionally (`rfl`).
   - In addition, `verification/SemanticBridge.lean` (`lake env lean --trust=0 verification/SemanticBridge.lean`, exit code 0) machine-checks without modifying any proof file that Commit `c3394198e3e713d26414ed6ffff0c052b638210e` also proves the textbook `Finset.Icc 1 N` positive-integer formulations (`classical_positive_proportion_Icc` and `classical_erdos_449_Icc`) defined purely from `Finset.Icc 1 N`, `Nat.divisors`, and divisibility `∣`.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `c3394198e3e713d26414ed6ffff0c052b638210e`.
   - `lake exe cache get && lake build` succeeded across all 18,873 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 JSP000364.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` exited with code 0.
   - `lake exe axioms --root JSP000364` audited all 5 local modules (145 declarations) and 11,431 dependency modules with 0 duplicate declarations, 0 megatheorems, and `axioms-used: ["propext","Classical.choice","Quot.sound"]`.
   - `lake exe runLinter --no-build` passed across all 5 modules (321 declarations, 19 linters), and `lake exe module-system JSP000364` passed cleanly.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`) verified all five exported target declarations (`Erdos449.erdos_449`, `Erdos449.erdos_449.variants.positive_density`, `JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt`, `JSP000364.erdos_449_symmetric`, `JSP000364.divisorCount_sq_le_occupiedDyadicBlockCount_mul`) with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully solve the original problem?** **Yes.**
   - Both the negative resolution of Erdős's `HasDensity 1` conjecture (under both ordered and symmetric divisor-pair conventions) and the arbitrary-multiplier positive-density theorem (`∀ K : ℝ`, positive natural-density subset and positive lower density of `{n | K * τ(n) < r(n)}`) are proved unconditionally from standard Lean 4 axioms using `TauCeti`'s Prime Number Theorem over $\mathbb{Q}$.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000364` (`problems/catalog-0301-0400.md`), `[ErGr80, p. 89]`, `[HaTe88, Section 4.6]`, Kevin Ford's commentary on `erdosproblems.com/449`, and `FormalConjecturesForMathlib/Data/Set/Density.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `JSP000364.lean`, standalone classical `Finset.Icc 1 N` semantic-bridge check, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external checker note**: `lake env lean --trust=0 JSP000364.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` passed (exit code 0). Note on `leanchecker`: in `leanprover/lean4:v4.36.0`, invoking `leanchecker` directly on downstream `module`-system `.olean` files crashes with signal 11 (exit 139), a toolchain binary limitation on `module` headers rather than a proof error; transitive axiom inspection (`#print axioms`) and `--trust=0` elaboration both pass cleanly.
- **Cache provenance**: Upstream `.olean` caches for `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) were hydrated from Google DeepMind's official `lake exe cache get` release artifacts, and all `JSP000364.*` modules were compiled from clean source.

## Target & File Hashes (Commit `c3394198e3e713d26414ed6ffff0c052b638210e`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `84aad9fdee4ad845c45b072dcf26298f53fb6a8c8d99f6a8668faedc2875e854`
- `lake-manifest.json`: `aef28f2cd3f5930e3c6368a8a2d7828d5133ead0f6aec811aff7e85d22375709`
- `JSP000364/Defs.lean`: `b9a3a2dc2ec80b7e2d65c2f30809451a2dc0e888de361b8849cc6b36484d2d0e`
- `JSP000364/ShortIntervalPrimes.lean`: `2e7edda7ec0189eb652ddfce7b1d057fec7447c0295aff788d42dc55f70dedf4`
- `JSP000364/CoprimeMultiplesDensity.lean`: `2e46f2746cbb4d0cf236a5f1923e898103e4e085ed2bf53d66b58a291c82fbb2`
- `JSP000364/Main.lean`: `5fc2979bbb5f0df5a6a1d0948ca7f234184d506d458f2b7dd0838870bf7375fe`
- `JSP000364.lean`: `0508bfd316e4ed60d6728042b2a9de3432f990356f56918d68a1325102a22bef`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos449.erdos_449` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos449.erdos_449.variants.positive_density` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000364.erdos_449_symmetric` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000364.divisorCount_sq_le_occupiedDyadicBlockCount_mul` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
