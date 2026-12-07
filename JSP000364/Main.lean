/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000364.Defs
public import JSP000364.ShortIntervalPrimes
public import JSP000364.CoprimeMultiplesDensity

/-!
# Complete Resolution of Erdős Problem #449 (`JSP-000364`)

Erdős Problem #449 (`[ErGr80, p. 89]`, Hall and Tenenbaum `[HaTe88, Section 4.6]`, Kevin Ford)
asks whether for every $\varepsilon > 0$, almost all positive integers $n$ satisfy
$r(n) < \varepsilon \tau(n)$, where $r(n)$ counts the pairs of divisors $(d_1, d_2)$ of $n$ with
$d_1 < d_2 < 2 d_1$ and $\tau(n)$ is the number of divisors of $n$.

Combining `JSP000364.exists_closeDivisorPairCount_gt_mul`, coprime supermultiplicativity
`JSP000364.closeDivisorPairCount_gt_of_coprime_mul`, and the positive natural asymptotic density
of coprime multiples `JSP000364.hasDensity_coprimeMultiples`, this module establishes the complete
negative resolution of Erdős Problem #449 together with its strong arbitrary-multiplier
positive-density theorem under both the one-sided ($d_1 < d_2 < 2 d_1$) and symmetric
($d_1 \ne d_2$, $d_1 < 2 d_2$, $d_2 < 2 d_1$) conventions:

- `JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt`: for every $K \in \mathbb{R}$,
  there exists a subset $S \subseteq \mathbb{N}$ of strictly positive natural asymptotic density
  such that every $n \in S$ satisfies $n > 0$ and $K \tau(n) < r(n)$.
- `JSP000364.lowerDensity_closeDivisorPairCount_gt_pos`: for every $K \in \mathbb{R}$,
  $0 < \underline{d}(\{n \in \mathbb{N} : K \tau(n) < r(n)\})$.
- `JSP000364.not_hasDensity_one_closeDivisorPairCount_lt`: for every $\varepsilon \in \mathbb{R}$,
  the set $\{n \in \mathbb{N} : r(n) < \varepsilon \tau(n)\}$ does **not** have natural asymptotic
  density $1$.
- `JSP000364.erdos_449`: complete negative answer to Erdős Problem #449 (`¬ ∀ ε > 0, ...`).
- `JSP000364.erdos_449_symmetric`: complete negative answer under the symmetric distinct close
  divisor-pair convention (`symmCloseDivisorPairCount`).
-/

@[expose] public section

namespace JSP000364

/-- Strong positive-density theorem (Hall–Tenenbaum `[HaTe88, Section 4.6]`, Ford): for every real
constant $K$, there exists a set $S \subseteq \mathbb{N}$ of strictly positive natural asymptotic
density such that every $n \in S$ satisfies $0 < n$ and $K \tau(n) < r(n)$. -/
theorem exists_hasPosDensity_subset_closeDivisorPairCount_gt (K : ℝ) :
    ∃ S : Set ℕ, S.HasPosDensity ∧
      ∀ n ∈ S, 0 < n ∧ K * (n.divisors.card : ℝ) < (closeDivisorPairCount n : ℝ) := by
  obtain ⟨M, hM2, hMK⟩ := exists_closeDivisorPairCount_gt_mul K
  refine ⟨coprimeMultiples M, hasPosDensity_coprimeMultiples hM2, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := pos_of_mem_coprimeMultiples hM2 hn
  rcases hn with ⟨⟨m, rfl⟩, hcop⟩
  have hm_div : M * m / M = m := Nat.mul_div_right m (by omega)
  rw [hm_div] at hcop
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hn_pos
  have hgt := closeDivisorPairCount_gt_of_coprime_mul hMK hcop.symm hm_ne
  exact ⟨hn_pos, by simpa [divisorCount] using hgt⟩

/-- For every real constant $K$, the set $\{n \in \mathbb{N} : K \tau(n) < r(n)\}$ has strictly
positive lower asymptotic density. -/
theorem lowerDensity_closeDivisorPairCount_gt_pos (K : ℝ) :
    0 < ({n : ℕ | K * (n.divisors.card : ℝ) < (closeDivisorPairCount n : ℝ)}).lowerDensity := by
  obtain ⟨S, ⟨δ, hδ_pos, hS_dens⟩, hS_sub⟩ :=
    exists_hasPosDensity_subset_closeDivisorPairCount_gt K
  have hsub : S ⊆ {n : ℕ | K * (n.divisors.card : ℝ) < (closeDivisorPairCount n : ℝ)} :=
    fun n hn ↦ (hS_sub n hn).2
  exact hδ_pos.trans_le (le_lowerDensity_of_subset_of_hasDensity hsub hS_dens)

/-- Pointwise refutation for every threshold $\varepsilon \in \mathbb{R}$: the set of integers $n$
with $r(n) < \varepsilon \tau(n)$ never has natural asymptotic density $1$. -/
theorem not_hasDensity_one_closeDivisorPairCount_lt (ε : ℝ) :
    ¬ ({n : ℕ | (closeDivisorPairCount n : ℝ) < ε * (n.divisors.card : ℝ)}).HasDensity 1 := by
  obtain ⟨S, ⟨δ, hδ_pos, hS_dens⟩, hS_sub⟩ :=
    exists_hasPosDensity_subset_closeDivisorPairCount_gt ε
  refine not_hasDensity_one_of_disjoint_posDensity hδ_pos hS_dens ?_
  rw [Set.disjoint_left]
  intro n hnS hnU
  have hgt := (hS_sub n hnS).2
  rw [Set.mem_ofPred] at hnU
  linarith

/-- Complete negative resolution of Erdős Problem #449 (`JSP-000364`): it is false that for every
$\varepsilon > 0$, almost all integers $n$ satisfy $r(n) < \varepsilon \tau(n)$. -/
theorem erdos_449 :
    ¬ (∀ ε : ℝ, 0 < ε →
        ({n : ℕ | (closeDivisorPairCount n : ℝ) < ε * (n.divisors.card : ℝ)}).HasDensity 1) := by
  intro hall
  exact not_hasDensity_one_closeDivisorPairCount_lt 1 (hall 1 one_pos)

/-- Strong positive-density theorem under the symmetric distinct within-factor-two divisor-pair
count `symmCloseDivisorPairCount n = 2 * r(n)`. -/
theorem lowerDensity_symmCloseDivisorPairCount_gt_pos (K : ℝ) :
    0 < ({n : ℕ | K * (n.divisors.card : ℝ) <
      (symmCloseDivisorPairCount n : ℝ)}).lowerDensity := by
  obtain ⟨S, ⟨δ, hδ_pos, hS_dens⟩, hS_sub⟩ :=
    exists_hasPosDensity_subset_closeDivisorPairCount_gt (K / 2)
  refine hδ_pos.trans_le (le_lowerDensity_of_subset_of_hasDensity ?_ hS_dens)
  intro n hn
  have hgt := (hS_sub n hn).2
  rw [Set.mem_ofPred, symmCloseDivisorPairCount_eq_two_mul]
  push_cast
  linarith

/-- Complete negative resolution of Erdős Problem #449 under the symmetric distinct within-factor-two
divisor-pair convention. -/
theorem erdos_449_symmetric :
    ¬ (∀ ε : ℝ, 0 < ε →
        ({n : ℕ | (symmCloseDivisorPairCount n : ℝ) <
          ε * (n.divisors.card : ℝ)}).HasDensity 1) := by
  intro hall
  obtain ⟨S, ⟨δ, hδ_pos, hS_dens⟩, hS_sub⟩ :=
    exists_hasPosDensity_subset_closeDivisorPairCount_gt 1
  refine not_hasDensity_one_of_disjoint_posDensity hδ_pos hS_dens ?_ (hall 2 two_pos)
  rw [Set.disjoint_left]
  intro n hnS hnU
  have hgt := (hS_sub n hnS).2
  rw [Set.mem_ofPred, symmCloseDivisorPairCount_eq_two_mul] at hnU
  push_cast at hnU
  linarith

end JSP000364

namespace Erdos449

/-- The close-divisor-pair counting function $r(n) = \#\{(d_1, d_2) : d_1 \mid n,\; d_2 \mid n,\;
d_1 < d_2 < 2 d_1\}$. -/
def r (n : ℕ) : ℕ :=
  JSP000364.closeDivisorPairCount n

/-- Erdős Problem #449 (`[ErGr80, p. 89]`): it is **not** true that for every $\varepsilon > 0$,
the set of $n \in \mathbb{N}$ satisfying $r(n) < \varepsilon \tau(n)$ has natural asymptotic
density $1$. -/
theorem erdos_449 :
    ¬ (∀ ε : ℝ, 0 < ε →
        ({n : ℕ | (r n : ℝ) < ε * (n.divisors.card : ℝ)}).HasDensity 1) :=
  JSP000364.erdos_449

/-- Strong positive-density strengthening (Hall–Tenenbaum `[HaTe88, Section 4.6]`, Ford): for every
real constant $K$, the set of integers $n$ satisfying $K \tau(n) < r(n)$ has strictly positive
lower asymptotic density (and contains a subset of strictly positive natural asymptotic density). -/
theorem erdos_449.variants.positive_density (K : ℝ) :
    0 < ({n : ℕ | K * (n.divisors.card : ℝ) < (r n : ℝ)}).lowerDensity :=
  JSP000364.lowerDensity_closeDivisorPairCount_gt_pos K

end Erdos449
