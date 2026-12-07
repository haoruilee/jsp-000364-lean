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
import JSP000364

/-!
# Independent Semantic Bridge for JSP-000364 (Erdős Problem #449)

Verifies without modifying any file of proof commit `c3394198e3e713d26414ed6ffff0c052b638210e` that:
1. `Set.partialDensity`, `Set.lowerDensity`, `Set.upperDensity`, `Set.HasDensity`, and
   `Set.HasPosDensity` match `FormalConjecturesForMathlib/Data/Set/Density.lean` definitionally
   (`rfl`), and `Erdos449.erdos_449` and `Erdos449.erdos_449.variants.positive_density` check by
   `rfl`.
2. Both the arbitrary-multiplier positive-proportion strengthening (`[HaTe88, Section 4.6]`, Ford)
   and the negative resolution of Erdős Problem #449 hold directly under textbook `Mathlib`-only
   `Finset.Icc 1 N` natural-density and divisibility-relation formulations, with zero dependence on
   custom density definitions.
-/

namespace JSP000364Audit

open Filter Finset Set
open scoped Topology

/-- Textbook classical count of ordered divisor pairs `(d₁, d₂)` of `n` satisfying
`1 ≤ d₁ ≤ n`, `1 ≤ d₂ ≤ n`, `d₁ ∣ n`, `d₂ ∣ n`, and `d₁ < d₂ < 2 * d₁`, defined directly from
`Finset.Icc` and divisibility `∣`. -/
def classicalCloseDivisorCount (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    fun p => p.1 ∣ n ∧ p.2 ∣ n ∧ p.1 < p.2 ∧ p.2 < 2 * p.1).card

/-- Exact equality `classicalCloseDivisorCount n = JSP000364.closeDivisorPairCount n` for every
`n : ℕ` (including `n = 0`). -/
theorem classicalCloseDivisorCount_eq (n : ℕ) :
    classicalCloseDivisorCount n = JSP000364.closeDivisorPairCount n := by
  unfold classicalCloseDivisorCount JSP000364.closeDivisorPairCount JSP000364.closeDivisorPairs
  congr 1
  ext ⟨a, b⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors, hn0,
      ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨_, ha_dvd, hb_dvd, hab, hb2a⟩
      exact ⟨⟨ha_dvd, hb_dvd⟩, hab, hb2a⟩
    · rintro ⟨⟨ha_dvd, hb_dvd⟩, hab, hb2a⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos ha_dvd hn_pos, Nat.le_of_dvd hn_pos ha_dvd⟩,
        ⟨Nat.pos_of_dvd_of_pos hb_dvd hn_pos, Nat.le_of_dvd hn_pos hb_dvd⟩⟩,
        ha_dvd, hb_dvd, hab, hb2a⟩

open scoped Classical in
private lemma partialDensity_succ_eq_card_Icc {S : Set ℕ} (hpos : ∀ n ∈ S, 0 < n) (N : ℕ) :
    S.partialDensity Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / ((N : ℝ) + 1) := by
  unfold Set.partialDensity
  have hnum : ((S ∩ Set.univ) ∩ Set.Iio (N + 1)) =
      (((Finset.Icc 1 N).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hnS, hlt⟩
      have h1 : 1 ≤ n := hpos n hnS
      exact ⟨⟨h1, by omega⟩, hnS⟩
    · rintro ⟨⟨_, hle⟩, hnS⟩
      exact ⟨hnS, by omega⟩
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio (N + 1)) =
      ((Finset.range (N + 1) : Finset ℕ) : Set ℕ) := by
    ext n
    simp
  rw [hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  push_cast
  rfl

open scoped Classical in
/-- **Classical Hall–Tenenbaum (`[HaTe88, Section 4.6]`) & Ford Positive-Proportion Theorem**
stated purely in terms of `Finset.Icc 1 N`, `Nat.divisors`, and `classicalCloseDivisorCount`:
for every real constant `K`, there exist `δ > 0` and `N₀ : ℕ` such that for every `N ≥ N₀`, at
least `δ * N` integers `n ∈ {1, ..., N}` satisfy `K * τ(n) < classicalCloseDivisorCount n`. -/
theorem classical_positive_proportion_Icc (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      δ * (N : ℝ) ≤ (((Finset.Icc 1 N).filter fun n =>
        K * (n.divisors.card : ℝ) < (classicalCloseDivisorCount n : ℝ)).card : ℝ) := by
  obtain ⟨S, ⟨α, hα_pos, hS_dens⟩, hS_prop⟩ :=
    JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt K
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => (hS_prop n hn).1
  have hε : 0 < α / 2 := half_pos hα_pos
  obtain ⟨B₀, hB₀⟩ := (Metric.tendsto_atTop.mp hS_dens) (α / 2) hε
  refine ⟨α / 2, hε, B₀, fun N hN => ?_⟩
  have hdist := hB₀ (N + 1) (by omega)
  rw [Real.dist_eq, partialDensity_succ_eq_card_Icc hpos N] at hdist
  have hge_half : α / 2 ≤ (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / ((N : ℝ) + 1) := by
    linarith [(abs_lt.mp hdist).1]
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcard_S : (α / 2) * ((N : ℝ) + 1) ≤ (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) :=
    (le_div_iff₀ hN1_pos).mp hge_half
  have hsub : (Finset.Icc 1 N).filter (· ∈ S) ⊆
      (Finset.Icc 1 N).filter (fun n =>
        K * (n.divisors.card : ℝ) < (classicalCloseDivisorCount n : ℝ)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rw [classicalCloseDivisorCount_eq]
    exact (hS_prop n hn.2).2
  have hle_card : (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n =>
        K * (n.divisors.card : ℝ) < (classicalCloseDivisorCount n : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hN_le : (α / 2) * (N : ℝ) ≤ (α / 2) * ((N : ℝ) + 1) := by nlinarith
  exact hN_le.trans (hcard_S.trans hle_card)

open scoped Classical in
/-- **Classical Erdős Problem #449** stated directly with `Finset.Icc 1 N` natural density:
it is false that for every `ε > 0`, the proportion of `n ∈ {1, ..., N}` satisfying
`classicalCloseDivisorCount n < ε * τ(n)` tends to `1` as `N → ∞`. -/
theorem classical_erdos_449_Icc :
    ¬ (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun N : ℕ =>
          (((Finset.Icc 1 N).filter fun n =>
            (classicalCloseDivisorCount n : ℝ) < ε * (n.divisors.card : ℝ)).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 1)) := by
  intro hall
  have htend := hall 1 one_pos
  obtain ⟨δ, hδ_pos, N₀, hN₀⟩ := classical_positive_proportion_Icc 1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) (δ / 2) (half_pos hδ_pos)
  let N := max (max N₀ N₁) 1
  have hN_ge0 : N₀ ≤ N := (le_max_left N₀ N₁).trans (le_max_left _ 1)
  have hN_ge1 : N₁ ≤ N := (le_max_right N₀ N₁).trans (le_max_left _ 1)
  have hN_pos_nat : 1 ≤ N := le_max_right _ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  set U := (Finset.Icc 1 N).filter fun n =>
    (classicalCloseDivisorCount n : ℝ) < 1 * (n.divisors.card : ℝ)
  set V := (Finset.Icc 1 N).filter fun n =>
    1 * (n.divisors.card : ℝ) < (classicalCloseDivisorCount n : ℝ)
  have hU_dist := hN₁ N hN_ge1
  rw [Real.dist_eq] at hU_dist
  have hU_gt : (1 - δ / 2) * (N : ℝ) < (U.card : ℝ) := by
    have hdiv : 1 - δ / 2 < (U.card : ℝ) / (N : ℝ) := by linarith [(abs_lt.mp hU_dist).1]
    exact (lt_div_iff₀ hN_pos).mp hdiv
  have hV_ge : δ * (N : ℝ) ≤ (V.card : ℝ) := hN₀ N hN_ge0
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro n hnU hnV
    rw [Finset.mem_filter] at hnU hnV
    linarith [hnU.2, hnV.2]
  have hunion_sub : U ∪ V ⊆ Finset.Icc 1 N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le_N : U.card + V.card ≤ N := by
    calc
      U.card + V.card = (U ∪ V).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hunion_sub
      _ = N := by simp
  have hsum_le_real : (U.card : ℝ) + (V.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsum_le_N
  nlinarith

/-- Verbatim definitional (`rfl`) checks against `FormalConjecturesForMathlib.Data.Set.Density`
and `Erdos449`. -/
theorem fc_density_defs_defeq (S A : Set ℕ) (b : ℕ) (α : ℝ) :
    S.partialDensity A b = ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard ∧
    S.lowerDensity A = atTop.liminf (fun n : ℕ => S.partialDensity A n) ∧
    S.upperDensity A = atTop.limsup (fun n : ℕ => S.partialDensity A n) ∧
    (S.HasDensity α A ↔ Tendsto (fun n : ℕ => S.partialDensity A n) atTop (𝓝 α)) ∧
    (S.HasPosDensity A ↔ ∃ δ : ℝ, 0 < δ ∧ S.HasDensity δ A) :=
  ⟨rfl, rfl, rfl, Iff.rfl, Iff.rfl⟩

theorem fc_erdos_449_defeq :
    (¬ (∀ ε : ℝ, 0 < ε →
        ({n : ℕ | (Erdos449.r n : ℝ) < ε * (n.divisors.card : ℝ)}).HasDensity 1)) :=
  Erdos449.erdos_449

theorem fc_positive_density_defeq (K : ℝ) :
    0 < ({n : ℕ | K * (n.divisors.card : ℝ) < (Erdos449.r n : ℝ)}).lowerDensity :=
  Erdos449.erdos_449.variants.positive_density K

/-- info: 'JSP000364Audit.fc_erdos_449_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_erdos_449_defeq

/-- info: 'JSP000364Audit.fc_positive_density_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_positive_density_defeq

/-- info: 'JSP000364Audit.classical_positive_proportion_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classical_positive_proportion_Icc

/-- info: 'JSP000364Audit.classical_erdos_449_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classical_erdos_449_Icc

end JSP000364Audit
