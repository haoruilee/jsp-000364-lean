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

/-!
# Natural Asymptotic Density of Coprime Multiples for `JSP-000364`

For an integer $M \ge 2$, let
$$S_M = \{n \in \mathbb{N} : M \mid n \;\wedge\; \gcd(n / M, M) = 1\}
      = \{M \cdot m : m \ge 1,\; \gcd(m, M) = 1\}.$$

This module proves:
1. `JSP000364.hasDensity_coprimeMultiples`: $S_M$ has exact natural asymptotic density
   $\varphi(M) / M^2$.
2. `JSP000364.hasPosDensity_coprimeMultiples`: $S_M$ has strictly positive natural asymptotic
   density.
3. `JSP000364.le_lowerDensity_of_subset_of_hasDensity` and
   `JSP000364.not_compl_hasDensity_one_of_subset_of_hasDensity`: general comparison lemmas
   transferring a positive-density subset $S \subseteq T$ to strictly positive lower asymptotic
   density of $T$ and refuting $(T^c).\mathrm{HasDensity}\ 1$.
-/

@[expose] public section

open Filter
open scoped Topology

namespace JSP000364

/-- The set of positive multiples `M * m` of `M` whose cofactor `m = n / M` is coprime to `M`. -/
def coprimeMultiples (M : ℕ) : Set ℕ :=
  {n : ℕ | M ∣ n ∧ Nat.Coprime (n / M) M}

/-- For `2 ≤ M`, every `n ∈ coprimeMultiples M` is strictly positive. -/
theorem pos_of_mem_coprimeMultiples {M n : ℕ} (hM : 2 ≤ M) (hn : n ∈ coprimeMultiples M) :
    0 < n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rcases hn with ⟨_, hcop⟩
    rw [Nat.zero_div, Nat.coprime_zero_left] at hcop
    omega
  · exact Nat.pos_of_ne_zero hn0

/-- Exact integer ceiling relation `M * m < b ↔ m < (b + M - 1) / M` for `1 ≤ M`. -/
private theorem mul_lt_iff_lt_ceilDiv {M b m : ℕ} (hM : 1 ≤ M) :
    M * m < b ↔ m < (b + M - 1) / M := by
  have hM_pos : 0 < M := by omega
  rcases eq_or_ne b 0 with rfl | hb0
  · have hdiv0 : (M - 1) / M = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv0]
  · constructor
    · intro hlt
      have hle : (m + 1) * M ≤ b + M - 1 := by
        rw [add_mul, one_mul, mul_comm m M]
        omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hM_pos).mpr hle)
    · intro hlt
      have hle : (m + 1) * M ≤ b + M - 1 :=
        (Nat.le_div_iff_mul_le hM_pos).mp (Nat.succ_le_of_lt hlt)
      rw [add_mul, one_mul, mul_comm m M] at hle
      omega

/-- Finite count of `m < T` coprime to `M`. -/
private def coprimeCount (M T : ℕ) : ℕ :=
  ((Finset.range T).filter fun m ↦ Nat.Coprime m M).card

/-- Periodicity of `Nat.Coprime · M` under translation by multiples of `M`. -/
private theorem coprime_mul_add_iff (M q r : ℕ) :
    Nat.Coprime (q * M + r) M ↔ Nat.Coprime r M := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  have hmod : (q * M + r) % M = r % M := by
    rw [add_comm, Nat.add_mul_mod_self_right]
  rw [Nat.gcd_comm (q * M + r) M, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]

/-- On `[0, M)`, `coprimeCount M M = M.totient`. -/
private theorem coprimeCount_self (M : ℕ) : coprimeCount M M = M.totient := by
  unfold coprimeCount Nat.totient
  congr 1
  exact Finset.filter_congr fun r _ ↦ Nat.coprime_comm

/-- Exact block-periodicity identity `coprimeCount M (q * M) = q * M.totient`. -/
private theorem coprimeCount_mul (M q : ℕ) : coprimeCount M (q * M) = q * M.totient := by
  induction q with
  | zero =>
      simp [coprimeCount]
  | succ q ih =>
      have hsplit : Finset.range ((q + 1) * M) =
          Finset.range (q * M) ∪ Finset.Ico (q * M) (q * M + M) := by
        have hmul : (q + 1) * M = q * M + M := by ring
        rw [hmul]
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (q * M)) (Finset.Ico (q * M) (q * M + M)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
      unfold coprimeCount at ih ⊢
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
      have hblock : ((Finset.Ico (q * M) (q * M + M)).filter (fun m ↦ Nat.Coprime m M)).card =
          ((Finset.range M).filter (fun r ↦ Nat.Coprime r M)).card := by
        refine Finset.card_bij (fun m _ ↦ m - q * M) ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Ico] at hm
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have heq : q * M + (m - q * M) = m := by omega
          have hcop := hm.2
          rw [← heq, coprime_mul_add_iff] at hcop
          exact hcop
        · intro m₁ hm₁ m₂ hm₂ hsub
          rw [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
          omega
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_range] at hr
          refine ⟨q * M + r, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_Ico, coprime_mul_add_iff]
          exact ⟨⟨by omega, by omega⟩, hr.2⟩
      rw [hblock]
      have htot : ((Finset.range M).filter (fun r ↦ Nat.Coprime r M)).card = M.totient :=
        coprimeCount_self M
      rw [htot, add_mul, one_mul]

/-- Monotonicity of `coprimeCount M` in the upper endpoint `T`. -/
private theorem coprimeCount_mono {M T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    coprimeCount M T₁ ≤ coprimeCount M T₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Sandwich bounds `(T / M) * φ(M) ≤ coprimeCount M T ≤ (T / M + 1) * φ(M)` for `1 ≤ M`. -/
private theorem coprimeCount_bounds {M T : ℕ} (hM : 1 ≤ M) :
    (T / M) * M.totient ≤ coprimeCount M T ∧ coprimeCount M T ≤ (T / M + 1) * M.totient := by
  have hlo : (T / M) * M ≤ T := Nat.div_mul_le_self T M
  have hhi : T ≤ (T / M + 1) * M := by
    have hlt : T < (T / M + 1) * M := by
      rw [add_mul, one_mul, mul_comm (T / M) M]
      exact Nat.lt_mul_div_succ T (by omega)
    exact hlt.le
  constructor
  · calc
      (T / M) * M.totient = coprimeCount M ((T / M) * M) := (coprimeCount_mul M (T / M)).symm
      _ ≤ coprimeCount M T := coprimeCount_mono hlo
  · calc
      coprimeCount M T ≤ coprimeCount M ((T / M + 1) * M) := coprimeCount_mono hhi
      _ = (T / M + 1) * M.totient := coprimeCount_mul M (T / M + 1)

/-- Cardinality identification `#((coprimeMultiples M ∩ univ) ∩ Iio b) = coprimeCount M ((b + M - 1) / M)`
for `2 ≤ M`. -/
private theorem ncard_coprimeMultiples_inter_Iio {M b : ℕ} (hM : 2 ≤ M) :
    ((coprimeMultiples M ∩ Set.univ) ∩ Set.Iio b).ncard = coprimeCount M ((b + M - 1) / M) := by
  let T := (b + M - 1) / M
  let F := ((Finset.range T).filter fun m ↦ Nat.Coprime m M).image (fun m ↦ M * m)
  have hset : (coprimeMultiples M ∩ Set.univ) ∩ Set.Iio b = (F : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, coprimeMultiples,
      Set.mem_ofPred, F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨m, rfl⟩, hcop⟩, hlt⟩
      have hm_div : M * m / M = m := Nat.mul_div_right m (by omega)
      rw [hm_div] at hcop
      have hm_lt : m < T := (mul_lt_iff_lt_ceilDiv (by omega)).mp hlt
      exact ⟨m, ⟨hm_lt, hcop⟩, rfl⟩
    · rintro ⟨m, ⟨hm_lt, hcop⟩, rfl⟩
      have hm_div : M * m / M = m := Nat.mul_div_right m (by omega)
      refine ⟨⟨⟨m, rfl⟩, ?_⟩, (mul_lt_iff_lt_ceilDiv (by omega)).mpr hm_lt⟩
      rwa [hm_div]
  rw [hset, Set.ncard_coe_finset]
  unfold F coprimeCount
  exact Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))

/-- For `2 ≤ M`, `coprimeMultiples M` has natural asymptotic density `φ(M) / M^2`. -/
theorem hasDensity_coprimeMultiples {M : ℕ} (hM : 2 ≤ M) :
    (coprimeMultiples M).HasDensity ((M.totient : ℝ) / (M : ℝ) ^ 2) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt ((3 * (M : ℝ)) / ε)
  refine ⟨max B₀ (M ^ 2 + 1), fun b hb ↦ ?_⟩
  have hb_ge_B₀ : B₀ ≤ b := (le_max_left _ _).trans hb
  have hb_ge_M2 : M ^ 2 + 1 ≤ b := (le_max_right _ _).trans hb
  have hb_pos : 0 < b := by omega
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have huniv_ncard : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
    have heq : (Set.univ : Set ℕ) ∩ Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext x
      simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  rw [Real.dist_eq, Set.partialDensity, ncard_coprimeMultiples_inter_Iio hM, huniv_ncard]
  set T : ℕ := (b + M - 1) / M
  obtain ⟨hcnt_lo, hcnt_hi⟩ := coprimeCount_bounds (M := M) (T := T) (by omega)
  --Relate `q = T / M` to `b / M^2`: `b ≤ (q + 1) * M^2` and `q * M^2 ≤ b + M - 1`.
  set q : ℕ := T / M
  have hT_mul_ge : b ≤ M * T := by
    by_contra hlt
    push Not at hlt
    have hfalse : T < T := (mul_lt_iff_lt_ceilDiv (M := M) (b := b) (m := T) (by omega)).mp hlt
    omega
  have hT_lt : T < (q + 1) * M := by
    dsimp [q]
    rw [add_mul, one_mul, mul_comm (T / M) M]
    exact Nat.lt_mul_div_succ T (by omega)
  have hb_le_q1 : b ≤ (q + 1) * M ^ 2 := by
    calc
      b ≤ M * T := hT_mul_ge
      _ ≤ M * ((q + 1) * M) := Nat.mul_le_mul_left M hT_lt.le
      _ = (q + 1) * M ^ 2 := by ring
  have hq_mul_le : q * M ^ 2 ≤ b + M := by
    have h1 : q * M ≤ T := Nat.div_mul_le_self T M
    have h2 : T * M ≤ b + M - 1 := Nat.div_mul_le_self (b + M - 1) M
    calc
      q * M ^ 2 = (q * M) * M := by ring
      _ ≤ T * M := Nat.mul_le_mul_right M h1
      _ ≤ b + M - 1 := h2
      _ ≤ b + M := Nat.sub_le _ _
  have htot_le_M : (M.totient : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
  have hlo_real : (M.totient : ℝ) / (M : ℝ) ^ 2 - (M.totient : ℝ) / (b : ℝ) ≤
      (coprimeCount M T : ℝ) / (b : ℝ) := by
    have h1 : ((q : ℝ) + 1) * (M : ℝ) ^ 2 ≥ (b : ℝ) := by exact_mod_cast hb_le_q1
    have hq_lb : (b : ℝ) / (M : ℝ) ^ 2 - 1 ≤ (q : ℝ) := by
      have hdiv : (b : ℝ) / (M : ℝ) ^ 2 ≤ (q : ℝ) + 1 :=
        (div_le_iff₀ (pow_pos hM_pos_real 2)).mpr h1
      linarith
    have hcnt_lb : ((b : ℝ) / (M : ℝ) ^ 2 - 1) * (M.totient : ℝ) ≤ (coprimeCount M T : ℝ) := by
      have hcast : (q : ℝ) * (M.totient : ℝ) ≤ (coprimeCount M T : ℝ) := by exact_mod_cast hcnt_lo
      exact (mul_le_mul_of_nonneg_right hq_lb (Nat.cast_nonneg _)).trans hcast
    calc
      (M.totient : ℝ) / (M : ℝ) ^ 2 - (M.totient : ℝ) / (b : ℝ)
        = (((b : ℝ) / (M : ℝ) ^ 2 - 1) * (M.totient : ℝ)) / (b : ℝ) := by
            field_simp [hb_real_pos.ne', hM_pos_real.ne']
      _ ≤ (coprimeCount M T : ℝ) / (b : ℝ) :=
            div_le_div_of_nonneg_right hcnt_lb hb_real_pos.le
  have hhi_real : (coprimeCount M T : ℝ) / (b : ℝ) ≤
      (M.totient : ℝ) / (M : ℝ) ^ 2 + 2 * (M : ℝ) / (b : ℝ) := by
    have h1 : (q : ℝ) * (M : ℝ) ^ 2 ≤ (b : ℝ) + (M : ℝ) := by exact_mod_cast hq_mul_le
    have hq_ub : (q : ℝ) ≤ (b : ℝ) / (M : ℝ) ^ 2 + (M : ℝ) / (M : ℝ) ^ 2 := by
      rw [← add_div]
      exact (le_div_iff₀ (pow_pos hM_pos_real 2)).mpr h1
    have hcnt_ub : (coprimeCount M T : ℝ) ≤
        ((b : ℝ) / (M : ℝ) ^ 2 + 2) * (M.totient : ℝ) := by
      have hcast : (coprimeCount M T : ℝ) ≤ ((q : ℝ) + 1) * (M.totient : ℝ) := by
        exact_mod_cast hcnt_hi
      have hM_div : (M : ℝ) / (M : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hM_pos_real 2)]
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        nlinarith
      exact hcast.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    calc
      (coprimeCount M T : ℝ) / (b : ℝ)
        ≤ (((b : ℝ) / (M : ℝ) ^ 2 + 2) * (M.totient : ℝ)) / (b : ℝ) :=
            div_le_div_of_nonneg_right hcnt_ub hb_real_pos.le
      _ = (M.totient : ℝ) / (M : ℝ) ^ 2 + 2 * (M.totient : ℝ) / (b : ℝ) := by
            field_simp [hb_real_pos.ne', hM_pos_real.ne']
      _ ≤ (M.totient : ℝ) / (M : ℝ) ^ 2 + 2 * (M : ℝ) / (b : ℝ) := by
            gcongr
  have habs : |(coprimeCount M T : ℝ) / (b : ℝ) - (M.totient : ℝ) / (M : ℝ) ^ 2| ≤
      2 * (M : ℝ) / (b : ℝ) := by
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have hle : (M.totient : ℝ) / (b : ℝ) ≤ 2 * (M : ℝ) / (b : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hb_real_pos.le
      linarith
    linarith
  have hlt_eps : 2 * (M : ℝ) / (b : ℝ) < ε := by
    rw [div_lt_iff₀ hb_real_pos]
    have hB_gt : 3 * (M : ℝ) < (B₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hB₀
    have hBb : (B₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge_B₀
    have hεB : (B₀ : ℝ) * ε ≤ (b : ℝ) * ε := mul_le_mul_of_nonneg_right hBb hε.le
    linarith
  exact habs.trans_lt hlt_eps

/-- For `2 ≤ M`, `coprimeMultiples M` has strictly positive natural asymptotic density. -/
theorem hasPosDensity_coprimeMultiples {M : ℕ} (hM : 2 ≤ M) :
    (coprimeMultiples M).HasPosDensity := by
  refine ⟨(M.totient : ℝ) / (M : ℝ) ^ 2, ?_, hasDensity_coprimeMultiples hM⟩
  have htot_pos : 0 < M.totient := Nat.totient_pos.mpr (by omega)
  positivity

/-- If `S ⊆ T` in `Set ℕ` and `S` has natural asymptotic density `δ`, then `δ ≤ T.lowerDensity`. -/
theorem le_lowerDensity_of_subset_of_hasDensity {S T : Set ℕ} {δ : ℝ}
    (hsub : S ⊆ T) (hS : S.HasDensity δ) :
    δ ≤ T.lowerDensity := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  have hbdd : BddAbove {a : ℝ | ∀ᶠ b : ℕ in atTop, a ≤ T.partialDensity Set.univ b} := by
    refine ⟨1, fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := ha.exists
    exact hb.trans (Set.partialDensity_le_one T Set.univ b)
  have hmono : ∀ b : ℕ, S.partialDensity Set.univ b ≤ T.partialDensity Set.univ b := by
    intro b
    unfold Set.partialDensity
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hfin : ((T ∩ Set.univ) ∩ Set.Iio b).Finite :=
      (Set.finite_lt_nat b).subset Set.inter_subset_right
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ hsub)) hfin
  by_contra hlt
  push Not at hlt
  set L := sSup {a : ℝ | ∀ᶠ b : ℕ in atTop, a ≤ T.partialDensity Set.univ b}
  have hε : 0 < (δ - L) / 2 := by linarith
  have hev_S : ∀ᶠ b : ℕ in atTop, δ - (δ - L) / 2 ≤ S.partialDensity Set.univ b := by
    have hdist := (Metric.tendsto_atTop.mp hS) ((δ - L) / 2) hε
    rcases hdist with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with b hb
    have hd := (abs_lt.mp (Real.dist_eq _ _ ▸ hN b hb)).1
    linarith
  have hev_T : ∀ᶠ b : ℕ in atTop, δ - (δ - L) / 2 ≤ T.partialDensity Set.univ b :=
    hev_S.mono fun b hb ↦ hb.trans (hmono b)
  have hle_L : δ - (δ - L) / 2 ≤ L := le_csSup hbdd hev_T
  linarith

/-- If `S ⊆ T` in `Set ℕ`, `S` has density `δ > 0`, and `U ∩ T = ∅`, then `U` cannot have
natural asymptotic density `1`. -/
theorem not_hasDensity_one_of_disjoint_posDensity {S U : Set ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hS : S.HasDensity δ) (hdisj : Disjoint S U) :
    ¬ U.HasDensity 1 := by
  intro hU
  have hsum_le : ∀ b : ℕ, S.partialDensity Set.univ b + U.partialDensity Set.univ b ≤ 1 := by
    intro b
    unfold Set.partialDensity
    rw [← add_div]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    have hfinS : ((S ∩ Set.univ) ∩ Set.Iio b).Finite :=
      (Set.finite_lt_nat b).subset Set.inter_subset_right
    have hfinU : ((U ∩ Set.univ) ∩ Set.Iio b).Finite :=
      (Set.finite_lt_nat b).subset Set.inter_subset_right
    have hfinUniv : ((Set.univ : Set ℕ) ∩ Set.Iio b).Finite :=
      (Set.finite_lt_nat b).subset Set.inter_subset_right
    have hd : Disjoint ((S ∩ Set.univ) ∩ Set.Iio b) ((U ∩ Set.univ) ∩ Set.Iio b) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hxS, _⟩, hxU, _⟩
      exact Set.disjoint_left.mp hdisj hxS hxU
    have hunion_sub :
        ((S ∩ Set.univ) ∩ Set.Iio b) ∪ ((U ∩ Set.univ) ∩ Set.Iio b) ⊆ Set.univ ∩ Set.Iio b := by
      intro x hx
      rcases hx with ⟨_, hxb⟩ | ⟨_, hxb⟩ <;> exact ⟨Set.mem_univ x, hxb⟩
    have hcard_eq :
        (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) + (((U ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) =
          ((((S ∩ Set.univ) ∩ Set.Iio b) ∪ ((U ∩ Set.univ) ∩ Set.Iio b)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_union_eq hd hfinS hfinU).symm
    rw [hcard_eq]
    exact_mod_cast Set.ncard_le_ncard hunion_sub hfinUniv
  have htend : Tendsto (fun b : ℕ ↦ S.partialDensity Set.univ b + U.partialDensity Set.univ b)
      atTop (𝓝 (δ + 1)) := hS.add hU
  have hle1 : δ + 1 ≤ 1 := le_of_tendsto htend (Filter.Eventually.of_forall hsum_le)
  linarith

end JSP000364
