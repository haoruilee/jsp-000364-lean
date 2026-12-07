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

public import Mathlib

/-!
# Definitions and Elementary Divisor Multiplicativity for Erdős Problem #449 (`JSP-000364`)

Erdős Problem #449 (`[ErGr80, p. 89]`) asks: for $n \ge 1$, let $r(n)$ count the pairs of
divisors $(d_1, d_2)$ of $n$ satisfying $d_1 < d_2 < 2 d_1$, and let $\tau(n)$ denote the total
number of divisors of $n$. Is it true that for every $\varepsilon > 0$,
$r(n) < \varepsilon \tau(n)$ holds for almost all $n$ (i.e., on a set of natural asymptotic
density $1$)?

The answer is **no** (Hall and Tenenbaum `[HaTe88, Section 4.6]`, Kevin Ford): in fact, for
every constant $K \in \mathbb{R}$, the set of positive integers $n$ satisfying
$r(n) > K \tau(n)$ has strictly positive lower asymptotic density (and contains an explicit set
of coprime multiples of positive natural asymptotic density).

This module defines:
- Natural asymptotic density, lower/upper density, and positive density on locally finite
  preorders (`Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`, `Set.HasDensity`,
  `Set.HasPosDensity`), matching `FormalConjecturesForMathlib.Data.Set.Density` definitionally;
- `JSP000364.divisorCount` ($\tau(n)$), `JSP000364.closeDivisorPairs`,
  `JSP000364.closeDivisorPairCount` ($r(n)$), and `JSP000364.symmCloseDivisorPairCount` ($2 r(n)$);
- Coprime multiplicativity of $\tau(n)$ and coprime supermultiplicativity
  $r(M) \tau(m) \le r(M m)$ for $\gcd(M, m) = 1$;
- Ford's dyadic Cauchy–Schwarz lower bound linking $2 r(n) + \tau(n)$ to half-dyadic divisor
  blocks.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Set

/-- The partial density of `S` (relative to `A`, defaulting to `Set.univ`) below `b`:
the proportion of elements of `A ∩ Iio b` that belong to `S`. -/
@[inline, nolint unusedArguments]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- The upper asymptotic density of `S` (relative to `A`), defined as the `limsup` of
`S.partialDensity A b` along `atTop`. -/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ S.partialDensity A b

/-- The lower asymptotic density of `S` (relative to `A`), defined as the `liminf` of
`S.partialDensity A b` along `atTop`. -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

/-- A set `S` has natural asymptotic density `α` (relative to `A`) if `S.partialDensity A b`
converges to `α` as `b → ∞`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

/-- A set `S` has strictly positive natural asymptotic density (relative to `A`). -/
def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

/-- Partial density never exceeds `1`. -/
theorem partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

/-- Partial density is always nonnegative. -/
theorem partialDensity_nonneg {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : 0 ≤ S.partialDensity A b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Set

namespace JSP000364

/-- The divisor-counting function $\tau(n) = \#\{d \in \mathbb{N} : d \mid n\}$. -/
def divisorCount (n : ℕ) : ℕ :=
  n.divisors.card

/-- The finite set of ordered divisor pairs $(d_1, d_2)$ of $n$ satisfying $d_1 < d_2 < 2 d_1$. -/
def closeDivisorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun p ↦ p.1 < p.2 ∧ p.2 < 2 * p.1

/-- The count $r(n)$ of ordered divisor pairs $(d_1, d_2)$ of $n$ with $d_1 < d_2 < 2 d_1$. -/
def closeDivisorPairCount (n : ℕ) : ℕ :=
  (closeDivisorPairs n).card

/-- The symmetric ordered count of distinct divisor pairs $(d_1, d_2)$ of $n$ within factor $2$
of one another ($d_1 \ne d_2$, $d_1 < 2 d_2$, and $d_2 < 2 d_1$). -/
def symmCloseDivisorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 < 2 * p.2 ∧ p.2 < 2 * p.1

/-- Cardinality of `symmCloseDivisorPairs n`, equal to $2 r(n)$. -/
def symmCloseDivisorPairCount (n : ℕ) : ℕ :=
  (symmCloseDivisorPairs n).card

/-- Membership characterization for `closeDivisorPairs n`. -/
@[simp]
theorem mem_closeDivisorPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ closeDivisorPairs n ↔
      p.1 ∈ n.divisors ∧ p.2 ∈ n.divisors ∧ p.1 < p.2 ∧ p.2 < 2 * p.1 := by
  simp [closeDivisorPairs, and_assoc]

/-- Concrete check: `closeDivisorPairCount 0 = 0`. -/
@[simp]
theorem closeDivisorPairCount_zero : closeDivisorPairCount 0 = 0 := by
  decide

/-- Concrete check: `closeDivisorPairCount 1 = 0`. -/
@[simp]
theorem closeDivisorPairCount_one : closeDivisorPairCount 1 = 0 := by
  decide

/-- Concrete check: `6` has divisors `{1, 2, 3, 6}`, with `(2, 3)` the unique close divisor pair. -/
theorem closeDivisorPairCount_six : closeDivisorPairCount 6 = 1 := by
  decide

/-- Concrete check: `12` has divisors `{1, 2, 3, 4, 6, 12}`, with close pairs
`(2, 3)`, `(3, 4)`, `(4, 6)`. -/
theorem closeDivisorPairCount_twelve : closeDivisorPairCount 12 = 3 := by
  decide

/-- The symmetric distinct within-factor-two divisor pair count equals twice
`closeDivisorPairCount n`. -/
theorem symmCloseDivisorPairCount_eq_two_mul (n : ℕ) :
    symmCloseDivisorPairCount n = 2 * closeDivisorPairCount n := by
  unfold symmCloseDivisorPairCount closeDivisorPairCount
  let B := (closeDivisorPairs n).image Prod.swap
  have hdisj : Disjoint (closeDivisorPairs n) B := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    rcases hp2 with ⟨⟨a, b⟩, hq, rfl⟩
    simp only [Prod.swap_prod_mk, mem_closeDivisorPairs] at hp1 hq
    omega
  have hunion : symmCloseDivisorPairs n = closeDivisorPairs n ∪ B := by
    ext ⟨a, b⟩
    simp only [symmCloseDivisorPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      mem_closeDivisorPairs, B, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne, hab, hba⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨ha, hb, hlt, hba⟩
      · exact Or.inr ⟨b, a, ⟨hb, ha, hgt, hab⟩, rfl, rfl⟩
    · rintro (⟨ha, hb, hlt, hba⟩ | ⟨x, y, ⟨hx, hy, hlt, hyx⟩, rfl, rfl⟩)
      · exact ⟨⟨ha, hb⟩, by omega, by omega, hba⟩
      · exact ⟨⟨hy, hx⟩, by omega, hyx, by omega⟩
  have hcardB : B.card = (closeDivisorPairs n).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB, two_mul]

/-- Coprime multiplicativity of `divisorCount`: if `Nat.Coprime M m`, then
`divisorCount (M * m) = divisorCount M * divisorCount m`. -/
theorem divisorCount_mul_of_coprime {M m : ℕ} (hcop : Nat.Coprime M m) :
    divisorCount (M * m) = divisorCount M * divisorCount m := by
  unfold divisorCount
  rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

/-- Coprime supermultiplicativity of `closeDivisorPairCount`: if `Nat.Coprime M m`, then
`closeDivisorPairCount M * divisorCount m ≤ closeDivisorPairCount (M * m)`. -/
theorem closeDivisorPairCount_mul_ge_of_coprime {M m : ℕ} (hcop : Nat.Coprime M m) :
    closeDivisorPairCount M * divisorCount m ≤ closeDivisorPairCount (M * m) := by
  unfold closeDivisorPairCount divisorCount
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x : (ℕ × ℕ) × ℕ ↦ (x.1.1 * x.2, x.1.2 * x.2)) ?_ ?_
  · rintro ⟨⟨d₁, d₂⟩, e⟩ hx
    rw [Finset.mem_coe, Finset.mem_product] at hx
    rcases hx with ⟨hpair, he⟩
    rw [mem_closeDivisorPairs] at hpair
    rcases hpair with ⟨hd₁, hd₂, hlt₁, hlt₂⟩
    rw [Nat.mem_divisors] at hd₁ hd₂ he
    rcases he with ⟨he_dvd, hm_ne⟩
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hm_ne)
    have hMm_ne : M * m ≠ 0 := mul_ne_zero hd₁.2 hm_ne
    rw [Finset.mem_coe, mem_closeDivisorPairs, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨mul_dvd_mul hd₁.1 he_dvd, hMm_ne⟩, ⟨mul_dvd_mul hd₂.1 he_dvd, hMm_ne⟩, ?_, ?_⟩
    · exact Nat.mul_lt_mul_of_pos_right hlt₁ he_pos
    · calc
        d₂ * e < (2 * d₁) * e := Nat.mul_lt_mul_of_pos_right hlt₂ he_pos
        _ = 2 * (d₁ * e) := by ring
  · rintro ⟨⟨d₁, d₂⟩, e⟩ hx ⟨⟨d₁', d₂'⟩, e'⟩ hy heq
    rw [Finset.mem_coe, Finset.mem_product] at hx hy
    rcases hx with ⟨hpair, he⟩
    rcases hy with ⟨hpair', he'⟩
    rw [mem_closeDivisorPairs] at hpair hpair'
    rcases hpair with ⟨hd₁, hd₂, _, _⟩
    rcases hpair' with ⟨hd₁', hd₂', _, _⟩
    rw [Nat.mem_divisors] at hd₁ hd₂ hd₁' hd₂' he he'
    rcases he with ⟨he_dvd, hm_ne⟩
    rcases he' with ⟨he'_dvd, _⟩
    dsimp only at heq
    injection heq with h1 h2
    have hd₁_eq : d₁ = d₁' := by
      have hcop1 : Nat.Coprime d₁ e' :=
        (hcop.coprime_dvd_left hd₁.1).coprime_dvd_right he'_dvd
      have hcop1' : Nat.Coprime d₁' e :=
        (hcop.coprime_dvd_left hd₁'.1).coprime_dvd_right he_dvd
      have hdvd1 : d₁ ∣ d₁' := hcop1.dvd_of_dvd_mul_right (h1 ▸ dvd_mul_right d₁ e)
      have hdvd1' : d₁' ∣ d₁ := hcop1'.dvd_of_dvd_mul_right (h1.symm ▸ dvd_mul_right d₁' e')
      exact Nat.dvd_antisymm hdvd1 hdvd1'
    subst hd₁_eq
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1 (Nat.pos_of_ne_zero hd₁.2)
    have he_eq : e = e' := Nat.eq_of_mul_eq_mul_left hd₁_pos h1
    subst he_eq
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hm_ne)
    have hd₂_eq : d₂ = d₂' := Nat.eq_of_mul_eq_mul_right he_pos h2
    subst hd₂_eq
    rfl

/-- Propagating a divisor-pair ratio lower bound `K * τ(M) < r(M)` to every positive coprime
multiple `M * m` (`Nat.Coprime M m`, `m ≠ 0`). -/
theorem closeDivisorPairCount_gt_of_coprime_mul {K : ℝ} {M m : ℕ}
    (hK : K * (divisorCount M : ℝ) < (closeDivisorPairCount M : ℝ))
    (hcop : Nat.Coprime M m) (hm : m ≠ 0) :
    K * (divisorCount (M * m) : ℝ) < (closeDivisorPairCount (M * m) : ℝ) := by
  have htau_m_pos : (0 : ℝ) < (divisorCount m : ℝ) := by
    unfold divisorCount
    have hmem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, hmem⟩)
  have hmul : (closeDivisorPairCount M : ℝ) * (divisorCount m : ℝ) ≤
      (closeDivisorPairCount (M * m) : ℝ) := by
    exact_mod_cast closeDivisorPairCount_mul_ge_of_coprime hcop
  calc
    K * (divisorCount (M * m) : ℝ)
      = (K * (divisorCount M : ℝ)) * (divisorCount m : ℝ) := by
          rw [divisorCount_mul_of_coprime hcop]
          push_cast
          ring
    _ < (closeDivisorPairCount M : ℝ) * (divisorCount m : ℝ) :=
          mul_lt_mul_of_pos_right hK htau_m_pos
    _ ≤ (closeDivisorPairCount (M * m) : ℝ) := hmul

/-- The dyadic exponent `⌊log₂ d⌋` of every divisor of `n`, collected as the occupied dyadic
divisor-block set of `n`. -/
def occupiedDyadicBlocks (n : ℕ) : Finset ℕ :=
  n.divisors.image (Nat.log 2)

/-- Number $\tau_2^+(n)$ of occupied dyadic intervals $[2^k, 2^{k+1})$ containing at least one
divisor of $n$. -/
def occupiedDyadicBlockCount (n : ℕ) : ℕ :=
  (occupiedDyadicBlocks n).card

/-- Elementary finite Cauchy–Schwarz inequality over `ℕ`:
`(∑ k ∈ S, f k) ^ 2 ≤ S.card * ∑ k ∈ S, (f k) ^ 2`. -/
private theorem sq_sum_le_card_mul_sum_sq_nat {α : Type*}
    (S : Finset α) (f : α → ℕ) :
    (∑ k ∈ S, f k) ^ 2 ≤ S.card * ∑ k ∈ S, f k ^ 2 := by
  have hint : ((∑ k ∈ S, (f k : ℤ))) ^ 2 ≤ (S.card : ℤ) * ∑ k ∈ S, (f k : ℤ) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : (∑ i ∈ S, ∑ j ∈ S, ((f i : ℤ) - (f j : ℤ)) ^ 2) =
        2 * ((S.card : ℤ) * ∑ k ∈ S, (f k : ℤ) ^ 2 - (∑ k ∈ S, (f k : ℤ)) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ i ∈ S, ∑ _j ∈ S, (f i : ℤ) ^ 2) = (S.card : ℤ) * ∑ i ∈ S, (f i : ℤ) ^ 2 := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : (∑ _i ∈ S, ∑ j ∈ S, (f j : ℤ) ^ 2) = (S.card : ℤ) * ∑ j ∈ S, (f j : ℤ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : (∑ i ∈ S, ∑ j ∈ S, 2 * (f i : ℤ) * (f j : ℤ)) =
          2 * (∑ k ∈ S, (f k : ℤ)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, h3]
      ring
    linarith
  exact_mod_cast hint

/-- Ford's Cauchy–Schwarz divisor concentration inequality: for every integer $n$,
$\tau(n)^2 \le \tau_2^+(n) \cdot (2 r(n) + \tau(n))$, since any two distinct divisors of $n$
falling in the same dyadic interval $[2^k, 2^{k+1})$ satisfy $d_1 < d_2 < 2 d_1$. -/
theorem divisorCount_sq_le_occupiedDyadicBlockCount_mul (n : ℕ) :
    divisorCount n ^ 2 ≤
      occupiedDyadicBlockCount n * (2 * closeDivisorPairCount n + divisorCount n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [divisorCount, occupiedDyadicBlockCount, occupiedDyadicBlocks]
  let fiber : ℕ → Finset ℕ := fun k ↦ n.divisors.filter fun d ↦ Nat.log 2 d = k
  have hsum_card : ∑ k ∈ occupiedDyadicBlocks n, (fiber k).card = divisorCount n := by
    simpa [divisorCount, occupiedDyadicBlocks, fiber] using
      (Finset.card_eq_sum_card_image (Nat.log 2) n.divisors).symm
  have hcs : (∑ k ∈ occupiedDyadicBlocks n, (fiber k).card) ^ 2 ≤
      (occupiedDyadicBlocks n).card * ∑ k ∈ occupiedDyadicBlocks n, (fiber k).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq_nat (occupiedDyadicBlocks n) (fun k ↦ (fiber k).card)
  have hsq_le : ∑ k ∈ occupiedDyadicBlocks n, (fiber k).card ^ 2 ≤
      symmCloseDivisorPairCount n + divisorCount n := by
    let diagU := (occupiedDyadicBlocks n).biUnion fun k ↦ fiber k ×ˢ fiber k
    have hcard_diagU : diagU.card = ∑ k ∈ occupiedDyadicBlocks n, (fiber k).card ^ 2 := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_product, sq]
      · intro k₁ _ k₂ _ hne
        change Disjoint (fiber k₁ ×ˢ fiber k₁) (fiber k₂ ×ˢ fiber k₂)
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rw [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    let diagN := n.divisors.image fun d ↦ (d, d)
    have hdisj_symm : Disjoint (symmCloseDivisorPairs n) diagN := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [symmCloseDivisorPairs, Finset.mem_filter] at h1
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨d, _, heq⟩
      injection heq with ha hb
      exact h1.2.1 (ha.symm.trans hb)
    have hsub : diagU ⊆ symmCloseDivisorPairs n ∪ diagN := by
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_biUnion] at hab
      rcases hab with ⟨k, _, hprod⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hprod
      rcases hprod with ⟨⟨ha_div, ha_log⟩, ⟨hb_div, hb_log⟩⟩
      rcases eq_or_ne a b with rfl | hne
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha_div, rfl⟩)
      · apply Finset.mem_union_left
        rw [symmCloseDivisorPairs, Finset.mem_filter, Finset.mem_product]
        have ha_pos : 0 < a :=
          Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha_div).1 (Nat.pos_of_ne_zero hn0)
        have hb_pos : 0 < b :=
          Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb_div).1 (Nat.pos_of_ne_zero hn0)
        have ha_lo : 2 ^ k ≤ a := ha_log ▸ Nat.pow_log_le_self 2 ha_pos.ne'
        have ha_hi : a < 2 ^ (k + 1) := ha_log ▸ Nat.lt_pow_succ_log_self one_lt_two a
        have hb_lo : 2 ^ k ≤ b := hb_log ▸ Nat.pow_log_le_self 2 hb_pos.ne'
        have hb_hi : b < 2 ^ (k + 1) := hb_log ▸ Nat.lt_pow_succ_log_self one_lt_two b
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        exact ⟨⟨ha_div, hb_div⟩, hne, by omega, by omega⟩
    have hcard_diagN : diagN.card = divisorCount n := by
      unfold diagN divisorCount
      exact Finset.card_image_of_injective _ fun x y h ↦ (Prod.mk.inj h).1
    calc
      ∑ k ∈ occupiedDyadicBlocks n, (fiber k).card ^ 2
        = diagU.card := hcard_diagU.symm
      _ ≤ (symmCloseDivisorPairs n ∪ diagN).card := Finset.card_le_card hsub
      _ = symmCloseDivisorPairCount n + divisorCount n := by
            rw [Finset.card_union_of_disjoint hdisj_symm, symmCloseDivisorPairCount, hcard_diagN]
  conv_lhs => rw [← hsum_card]
  refine hcs.trans ?_
  unfold occupiedDyadicBlockCount
  rw [← symmCloseDivisorPairCount_eq_two_mul]
  exact Nat.mul_le_mul_left _ hsq_le

end JSP000364
