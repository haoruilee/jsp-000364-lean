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
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem

/-!
# Short-Ratio Prime Clusters and Clustered-Divisor Witnesses for `JSP-000364`

Using the unconditional Prime Number Theorem over $\mathbb{Q}$ from `TauCeti`
(`TauCeti.primeCount_univ_isEquivalent_div_log` specialized to $\mathbb{Q}$ via
`TauCeti.primeSummatory_rat_eq_sum_primesLE`), this module proves:

1. `JSP000364.primesLE_card_isEquivalent_div_log`:
   `#(Nat.primesLE ⌊x⌋₊) ~ x / log x` as `x → ∞`.
2. `JSP000364.exists_finset_primes_in_open_ratio`: for every `c > 1` and `m : ℕ`, there exist
   `B ≥ 2` and a finite set `P` of `m` distinct primes satisfying `B < p < c * B` for all `p ∈ P`.
3. `JSP000364.exists_closeDivisorPairCount_gt_mul`: for every real constant `K`, taking `c = 2^{1/s}`
   with `s` sufficiently large and `M = ∏ p ∈ P, p` over `2s` primes in `(B, 2^{1/s} B)` forces all
   `binom(2s, s)` balanced `s`-prime divisors of `M` into the single dyadic interval `(B^s, 2 B^s)`,
   yielding `2 ≤ M` and `K * τ(M) < r(M)`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace JSP000364

/-- Over `ℚ`, `TauCeti.primeCount ℚ Set.univ x` equals the cardinality of `Nat.primesLE ⌊x⌋₊`. -/
private theorem primeCount_rat_univ_eq_card_primesLE (x : ℝ) :
    TauCeti.primeCount ℚ Set.univ x = ((Nat.primesLE ⌊x⌋₊).card : ℝ) := by
  rw [TauCeti.primeCount_apply]
  have h1 : (∑ v ∈ TauCeti.primesLE ℚ x,
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))).indicator
        (fun _ ↦ (1 : ℝ)) v) =
      TauCeti.primeSummatory ℚ (fun v ↦ (fun _ : ℕ ↦ (1 : ℝ)) (Ideal.absNorm v.asIdeal)) x := by
    rw [TauCeti.primeSummatory_apply]
    simp
  change (∑ v ∈ TauCeti.primesLE ℚ x,
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))).indicator
        (fun _ ↦ (1 : ℝ)) v) = ((Nat.primesLE ⌊x⌋₊).card : ℝ)
  rw [h1, TauCeti.primeSummatory_rat_eq_sum_primesLE (fun _ : ℕ ↦ (1 : ℝ)) x]
  simp

/-- Unconditional Prime Number Theorem for rational primes:
`((Nat.primesLE ⌊x⌋₊).card : ℝ) ~[atTop] x / Real.log x`. -/
theorem primesLE_card_isEquivalent_div_log :
    (fun x : ℝ ↦ ((Nat.primesLE ⌊x⌋₊).card : ℝ)) ~[atTop] fun x : ℝ ↦ x / Real.log x := by
  have heq : (fun x : ℝ ↦ ((Nat.primesLE ⌊x⌋₊).card : ℝ)) = TauCeti.primeCount ℚ Set.univ := by
    ext x
    exact (primeCount_rat_univ_eq_card_primesLE x).symm
  rw [heq]
  exact TauCeti.primeCount_univ_isEquivalent_div_log (K := ℚ)

/-- Limit form of the Prime Number Theorem:
`((Nat.primesLE ⌊x⌋₊).card : ℝ) / (x / Real.log x) → 1` as `x → ∞`. -/
theorem tendsto_card_primesLE_div_x_div_log :
    Tendsto (fun x : ℝ ↦ ((Nat.primesLE ⌊x⌋₊).card : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [ eventually_gt_atTop (2 : ℝ) ] with x hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    exact div_ne_zero (by linarith) hlog.ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp primesLE_card_isEquivalent_div_log

/-- For every ratio `1 < α`, the count of primes in `(B, α * B]` diverges to `+∞` as `B → ∞`. -/
private theorem tendsto_card_primes_sdiff_atTop {α : ℝ} (hα : 1 < α) :
    Tendsto (fun B : ℕ ↦ ((Nat.primesLE ⌊α * (B : ℝ)⌋₊ \ Nat.primesLE B).card : ℝ))
      atTop atTop := by
  have hα_pos : 0 < α := by linarith
  have htend_B : Tendsto (fun B : ℕ ↦ (B : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_αB : Tendsto (fun B : ℕ ↦ α * (B : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hα_pos htend_B
  have hpi_B : Tendsto (fun B : ℕ ↦
      ((Nat.primesLE B).card : ℝ) / ((B : ℝ) / Real.log (B : ℝ))) atTop (𝓝 1) := by
    have hcomp := tendsto_card_primesLE_div_x_div_log.comp htend_B
    exact hcomp.congr fun B ↦ by simp [Function.comp, Nat.floor_natCast]
  have hpi_αB : Tendsto (fun B : ℕ ↦
      ((Nat.primesLE ⌊α * (B : ℝ)⌋₊).card : ℝ) / ((α * (B : ℝ)) / Real.log (α * (B : ℝ))))
      atTop (𝓝 1) :=
    tendsto_card_primesLE_div_x_div_log.comp htend_αB
  have hlog_ratio : Tendsto (fun B : ℕ ↦ Real.log (B : ℝ) / Real.log (α * (B : ℝ)))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun B : ℕ ↦ (Real.log α) / Real.log (B : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htend_B)).add tendsto_const_nhds
    rw [zero_add] at hinv
    have hinv' : Tendsto (fun B : ℕ ↦ ((Real.log α) / Real.log (B : ℝ) + 1)⁻¹) atTop (𝓝 1⁻¹) :=
      hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv'
    refine hinv'.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hlogB_ne : Real.log (B : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
    rw [Real.log_mul hα_pos.ne' hB_pos.ne']
    field_simp [hlogB_ne]
  have hscaled_αB : Tendsto (fun B : ℕ ↦
      ((Nat.primesLE ⌊α * (B : ℝ)⌋₊).card : ℝ) / ((B : ℝ) / Real.log (B : ℝ))) atTop (𝓝 α) := by
    have hprod := (hpi_αB.mul hlog_ratio).const_mul α
    have hlim : α * (1 * 1) = α := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
    have hlogαB_pos : 0 < Real.log (α * (B : ℝ)) :=
      Real.log_pos (by nlinarith)
    field_simp [hB_pos.ne', hlogB_pos.ne', hlogαB_pos.ne', hα_pos.ne']
  have hdiff_ratio : Tendsto (fun B : ℕ ↦
      (((Nat.primesLE ⌊α * (B : ℝ)⌋₊ \ Nat.primesLE B).card : ℝ)) /
        ((B : ℝ) / Real.log (B : ℝ))) atTop (𝓝 (α - 1)) := by
    have hsub := hscaled_αB.sub hpi_B
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with B hB
    have hle : B ≤ ⌊α * (B : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      nlinarith
    have hsubset : Nat.primesLE B ⊆ Nat.primesLE ⌊α * (B : ℝ)⌋₊ := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans hle, hp.2⟩
    rw [Finset.card_sdiff_of_subset hsubset, Nat.cast_sub (Finset.card_le_card hsubset), sub_div]
  have hx_div_log : Tendsto (fun B : ℕ ↦ (B : ℝ) / Real.log (B : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun B : ℕ ↦ Real.log (B : ℝ) / (B : ℝ)) atTop (𝓝 0) :=
      h1.comp htend_B
    have hpos : ∀ᶠ B : ℕ in atTop, 0 < Real.log (B : ℝ) / (B : ℝ) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with B hB
      exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < B by omega))) (by positivity)
    have hnhds : Tendsto (fun B : ℕ ↦ Real.log (B : ℝ) / (B : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h2, hpos⟩
    exact (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun B ↦ by simp [inv_div]
  have hmul_top : Tendsto (fun B : ℕ ↦
      ((((Nat.primesLE ⌊α * (B : ℝ)⌋₊ \ Nat.primesLE B).card : ℝ)) /
        ((B : ℝ) / Real.log (B : ℝ))) * ((B : ℝ) / Real.log (B : ℝ))) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hα) hdiff_ratio hx_div_log
  refine hmul_top.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with B hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hne : (B : ℝ) / Real.log (B : ℝ) ≠ 0 := div_ne_zero hB_pos.ne' hlogB_pos.ne'
  exact div_mul_cancel₀ _ hne

/-- For every real `c > 1` and natural `m`, there exist `B ≥ 2` and a `Finset ℕ` `P` of
cardinality `m` consisting of primes strictly inside `(B, c * B)`. -/
theorem exists_finset_primes_in_open_ratio {c : ℝ} (hc : 1 < c) (m : ℕ) :
    ∃ (B : ℕ) (P : Finset ℕ),
      2 ≤ B ∧ P.card = m ∧ ∀ p ∈ P, p.Prime ∧ (B : ℝ) < (p : ℝ) ∧ (p : ℝ) < c * (B : ℝ) := by
  let α : ℝ := (1 + c) / 2
  have hα1 : 1 < α := by dsimp [α]; linarith
  have hαc : α < c := by dsimp [α]; linarith
  have htend := (tendsto_card_primes_sdiff_atTop hα1).eventually_ge_atTop (m : ℝ)
  obtain ⟨B, hB2, hcard_ge⟩ := (eventually_ge_atTop 2 |>.and htend).exists
  have hcard_nat : m ≤ (Nat.primesLE ⌊α * (B : ℝ)⌋₊ \ Nat.primesLE B).card := by
    exact_mod_cast hcard_ge
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hcard_nat
  refine ⟨B, P, hB2, hP_card, fun p hpP ↦ ?_⟩
  have hp := hP_sub hpP
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
  rcases hp with ⟨⟨hp_le, hp_prime⟩, hp_not_le⟩
  have hp_gt : B < p := by
    by_contra hle
    exact hp_not_le ⟨Nat.le_of_not_lt hle, hp_prime⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hαB_nonneg : 0 ≤ α * (B : ℝ) := by nlinarith
  have hp_lt_cB : (p : ℝ) < c * (B : ℝ) := by
    calc
      (p : ℝ) ≤ (⌊α * (B : ℝ)⌋₊ : ℝ) := by exact_mod_cast hp_le
      _ ≤ α * (B : ℝ) := Nat.floor_le hαB_nonneg
      _ < c * (B : ℝ) := mul_lt_mul_of_pos_right hαc hB_pos
  exact ⟨hp_prime, by exact_mod_cast hp_gt, hp_lt_cB⟩

/-- If `P` is a finite set of primes, `I ↦ ∏ p ∈ I, p` maps `P.powerset` bijectively onto
`(∏ p ∈ P, p).divisors`. -/
private theorem image_powerset_prod_eq_divisors {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    P.powerset.image (fun I : Finset ℕ ↦ ∏ p ∈ I, p) = (∏ p ∈ P, p).divisors := by
  induction P using Finset.cons_induction with
  | empty =>
      simp
  | cons q P₀ hq ih =>
      have hq_prime : q.Prime := hP q (Finset.mem_cons_self q P₀)
      have hP₀ : ∀ p ∈ P₀, p.Prime := fun p hp ↦ hP p (Finset.mem_cons_of_mem hp)
      have ih' := ih hP₀
      have hM₀_ne : (∏ p ∈ P₀, p) ≠ 0 :=
        (Finset.prod_pos fun p hp ↦ (hP₀ p hp).pos).ne'
      have hM_ne : (∏ p ∈ Finset.cons q P₀ hq, p) ≠ 0 := by
        rw [Finset.prod_cons]
        exact mul_ne_zero hq_prime.ne_zero hM₀_ne
      ext d
      simp only [Finset.mem_image, Finset.mem_powerset, Nat.mem_divisors]
      constructor
      · rintro ⟨I, hI_sub, rfl⟩
        exact ⟨Finset.prod_dvd_prod_of_subset I (Finset.cons q P₀ hq) id hI_sub, hM_ne⟩
      · rintro ⟨hd_dvd, _⟩
        rw [Finset.prod_cons, Nat.dvd_mul] at hd_dvd
        rcases hd_dvd with ⟨a, b, ha_dvd, hb_dvd, rfl⟩
        have ha_mem : a ∈ q.divisors := Nat.mem_divisors.mpr ⟨ha_dvd, hq_prime.ne_zero⟩
        rw [hq_prime.divisors] at ha_mem
        have hb_mem : b ∈ (∏ p ∈ P₀, p).divisors := Nat.mem_divisors.mpr ⟨hb_dvd, hM₀_ne⟩
        rw [← ih', Finset.mem_image] at hb_mem
        rcases hb_mem with ⟨I₀, hI₀_mem, rfl⟩
        rw [Finset.mem_powerset] at hI₀_mem
        rcases Finset.mem_insert.mp ha_mem with rfl | ha_q
        · refine ⟨I₀, fun x hx ↦ Finset.mem_cons_of_mem (hI₀_mem hx), ?_⟩
          simp
        · rw [Finset.mem_singleton] at ha_q
          rw [ha_q]
          have hqI₀ : q ∉ I₀ := fun h ↦ hq (hI₀_mem h)
          refine ⟨insert q I₀, ?_, Finset.prod_insert hqI₀⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with hxq | hx₀
          · rw [hxq]
            exact Finset.mem_cons_self q P₀
          · exact Finset.mem_cons_of_mem (hI₀_mem hx₀)

/-- On subsets of a `Finset` of primes, the subset-product map `I ↦ ∏ p ∈ I, p` is injective. -/
private theorem injOn_powerset_prod_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun I : Finset ℕ ↦ ∏ p ∈ I, p) (P.powerset : Set (Finset ℕ)) := by
  intro I hI J hJ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hI hJ
  have hsub : ∀ {A B : Finset ℕ}, A ⊆ P → B ⊆ P → (∏ p ∈ A, p) = (∏ p ∈ B, p) → A ⊆ B := by
    intro A B hA hB hprod q hqA
    have hq_prime : q.Prime := hP q (hA hqA)
    have hdvd : q ∣ ∏ p ∈ B, p := hprod ▸ Finset.dvd_prod_of_mem id hqA
    rcases hq_prime.prime.exists_mem_finset_dvd hdvd with ⟨r, hrB, hqr⟩
    have hr_prime : r.Prime := hP r (hB hrB)
    exact ((Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hqr) ▸ hrB
  exact Finset.Subset.antisymm (hsub hI hJ heq) (hsub hJ hI heq.symm)

/-- Strict inequality of products of positive real terms over a nonempty `Finset`. -/
private theorem prod_lt_prod_real_of_nonempty {α : Type*} {I : Finset α}
    {f g : α → ℝ} (hI : I.Nonempty) (hf : ∀ x ∈ I, 0 < f x) (hlt : ∀ x ∈ I, f x < g x) :
    ∏ x ∈ I, f x < ∏ x ∈ I, g x := by
  induction I using Finset.cons_induction with
  | empty =>
      exact absurd hI Finset.not_nonempty_empty
  | cons a J ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha_pos : 0 < f a := hf a (Finset.mem_cons_self a J)
      have ha_lt : f a < g a := hlt a (Finset.mem_cons_self a J)
      have hga_pos : 0 < g a := ha_pos.trans ha_lt
      by_cases hJ : J.Nonempty
      · have ihJ := ih hJ (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
            (fun x hx ↦ hlt x (Finset.mem_cons_of_mem hx))
        have hJf_pos : 0 < ∏ x ∈ J, f x :=
          Finset.prod_pos fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)
        exact mul_lt_mul'' ha_lt ihJ ha_pos.le hJf_pos.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
        simpa using ha_lt

/-- For every real constant `K`, there exists an integer `M ≥ 2` such that
`K * (divisorCount M : ℝ) < (closeDivisorPairCount M : ℝ)`. -/
theorem exists_closeDivisorPairCount_gt_mul (K : ℝ) :
    ∃ M : ℕ, 2 ≤ M ∧ K * (divisorCount M : ℝ) < (closeDivisorPairCount M : ℝ) := by
  -- Choose `s ≥ 1` large enough that `(2 ^ s / (2 * s + 1)) ^ 2 > 4 * max K 0 + 5`.
  have hlim : Tendsto (fun s : ℕ ↦ ((2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1)) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x / Real.exp (Real.log 2 * x)) atTop (𝓝 0) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.const_mul_atTop hlog2 tendsto_id)
      have hpow : Tendsto (fun x : ℝ ↦ (Real.log 2)⁻¹ * ((Real.log 2 * x) ^ 1 *
          Real.exp (-(Real.log 2 * x)))) atTop (𝓝 ((Real.log 2)⁻¹ * 0)) :=
        hc.const_mul (Real.log 2)⁻¹
      rw [mul_zero] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.exp_neg, pow_one]
      field_simp [hlog2.ne']
    have h2 : Tendsto (fun s : ℕ ↦ ((2 : ℝ) * (s : ℝ) + 1) / (2 : ℝ) ^ s) atTop (𝓝 0) := by
      have hnat := h1.comp tendsto_natCast_atTop_atTop
      have hcomb : Tendsto (fun s : ℕ ↦ (2 : ℝ) * ((s : ℝ) / Real.exp (Real.log 2 * (s : ℝ))) +
          ((2 : ℝ)⁻¹) ^ s) atTop (𝓝 (2 * 0 + 0)) :=
        (hnat.const_mul 2).add (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun s ↦ ?_
      rw [Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast, inv_pow]
      ring
    have hpos : ∀ᶠ s : ℕ in atTop, 0 < ((2 : ℝ) * (s : ℝ) + 1) / (2 : ℝ) ^ s := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with s _
      positivity
    have hinv : Tendsto (fun s : ℕ ↦ (2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1)) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h2, hpos⟩)).congr
        fun s ↦ by simp [inv_div]
    exact Filter.Tendsto.atTop_mul_atTop₀ hinv hinv |>.congr fun s ↦ (sq _).symm
  obtain ⟨s, hs1, hsK⟩ := (eventually_ge_atTop 1 |>.and
    (hlim.eventually_gt_atTop (4 * max K 0 + 5))).exists
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let c : ℝ := (2 : ℝ) ^ (1 / (s : ℝ))
  have hc1 : 1 < c := by
    dsimp [c]
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by positivity)
  obtain ⟨B, P, hB2, hP_card, hP_props⟩ := exists_finset_primes_in_open_ratio hc1 (2 * s)
  have hP_primes : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP_props p hp).1
  let M : ℕ := ∏ p ∈ P, p
  have hM2 : 2 ≤ M := by
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := hne
    have hp₀_ge : 2 ≤ p₀ := (hP_primes p₀ hp₀).two_le
    have hrest : 1 ≤ ∏ p ∈ P.erase p₀, p :=
      Finset.one_le_prod fun p hp ↦ (hP_primes p (Finset.mem_of_mem_erase hp)).pos
    have hmul : M = p₀ * ∏ p ∈ P.erase p₀, p := (Finset.mul_prod_erase P id hp₀).symm
    nlinarith
  have htauM : divisorCount M = 2 ^ (2 * s) := by
    unfold divisorCount
    rw [← image_powerset_prod_eq_divisors hP_primes,
      Finset.card_image_of_injOn (injOn_powerset_prod_of_primes hP_primes),
      Finset.card_powerset, hP_card]
  -- Every `I ∈ P.powersetCard s` gives a divisor `d_I = ∏ p ∈ I, p` strictly in `(B^s, 2 * B^s)`.
  let prodMap : Finset ℕ → ℕ := fun I ↦ ∏ p ∈ I, p
  have hpowCard_sub : (P.powersetCard s : Set (Finset ℕ)) ⊆ (P.powerset : Set (Finset ℕ)) := by
    intro I hI
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hI
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hI.1)
  have hinj_s : Set.InjOn prodMap (P.powersetCard s : Set (Finset ℕ)) :=
    (injOn_powerset_prod_of_primes hP_primes).mono hpowCard_sub
  have hbounds : ∀ I ∈ P.powersetCard s,
      (B : ℝ) ^ s < (prodMap I : ℝ) ∧ (prodMap I : ℝ) < 2 * (B : ℝ) ^ s := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    rcases hI with ⟨hI_sub, hI_card⟩
    have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
    have hB_real_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hlo : (B : ℝ) ^ s < (prodMap I : ℝ) := by
      calc
        (B : ℝ) ^ s = ∏ _p ∈ I, (B : ℝ) := by rw [Finset.prod_const, hI_card]
        _ < ∏ p ∈ I, (p : ℝ) :=
              prod_lt_prod_real_of_nonempty hI_nonempty (fun _ _ ↦ hB_real_pos)
                (fun p hp ↦ (hP_props p (hI_sub hp)).2.1)
        _ = (prodMap I : ℝ) := by simp [prodMap]
    have hhi : (prodMap I : ℝ) < 2 * (B : ℝ) ^ s := by
      have hc_pow : c ^ s = 2 := by
        dsimp [c]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hs_pos.ne',
          Real.rpow_one]
      calc
        (prodMap I : ℝ) = ∏ p ∈ I, (p : ℝ) := by simp [prodMap]
        _ < ∏ _p ∈ I, (c * (B : ℝ)) :=
              prod_lt_prod_real_of_nonempty hI_nonempty
                (fun p hp ↦ hB_real_pos.trans (hP_props p (hI_sub hp)).2.1)
                (fun p hp ↦ (hP_props p (hI_sub hp)).2.2)
        _ = (c * (B : ℝ)) ^ s := by rw [Finset.prod_const, hI_card]
        _ = 2 * (B : ℝ) ^ s := by rw [mul_pow, hc_pow]
    exact ⟨hlo, hhi⟩
  -- Every distinct ordered pair `(I, J)` in `P.powersetCard s` gives `(d_I, d_J) ∈ symmCloseDivisorPairs M`.
  have hsymm_ge : ((2 * s).choose s) * ((2 * s).choose s - 1) ≤ symmCloseDivisorPairCount M := by
    unfold symmCloseDivisorPairCount
    have hoff_card : (P.powersetCard s).offDiag.card =
        ((2 * s).choose s) * ((2 * s).choose s - 1) := by
      rw [Finset.offDiag_card, Finset.card_powersetCard, hP_card,
        Nat.mul_sub_left_distrib, mul_one]
    rw [← hoff_card]
    refine Finset.card_le_card_of_injOn (fun x : Finset ℕ × Finset ℕ ↦ (prodMap x.1, prodMap x.2))
      ?_ ?_
    · rintro ⟨I, J⟩ hx
      rw [Finset.mem_coe, Finset.mem_offDiag] at hx
      rcases hx with ⟨hI, hJ, hIJ⟩
      have hdI_mem : prodMap I ∈ M.divisors := by
        rw [← image_powerset_prod_eq_divisors hP_primes]
        exact Finset.mem_image.mpr ⟨I, hpowCard_sub hI, rfl⟩
      have hdJ_mem : prodMap J ∈ M.divisors := by
        rw [← image_powerset_prod_eq_divisors hP_primes]
        exact Finset.mem_image.mpr ⟨J, hpowCard_sub hJ, rfl⟩
      have hne_d : prodMap I ≠ prodMap J := fun heq ↦ hIJ (hinj_s hI hJ heq)
      obtain ⟨hI_lo, hI_hi⟩ := hbounds I hI
      obtain ⟨hJ_lo, hJ_hi⟩ := hbounds J hJ
      have hIJ_lt : prodMap I < 2 * prodMap J := by
        have : (prodMap I : ℝ) < (2 * prodMap J : ℕ) := by
          push_cast
          linarith
        exact_mod_cast this
      have hJI_lt : prodMap J < 2 * prodMap I := by
        have : (prodMap J : ℝ) < (2 * prodMap I : ℕ) := by
          push_cast
          linarith
        exact_mod_cast this
      rw [Finset.mem_coe, symmCloseDivisorPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hdI_mem, hdJ_mem⟩, hne_d, hIJ_lt, hJI_lt⟩
    · rintro ⟨I₁, J₁⟩ hx₁ ⟨I₂, J₂⟩ hx₂ heq
      rw [Finset.mem_coe, Finset.mem_offDiag] at hx₁ hx₂
      dsimp only at heq
      injection heq with h1 h2
      exact Prod.ext (hinj_s hx₁.1 hx₂.1 h1) (hinj_s hx₁.2.1 hx₂.2.1 h2)
  -- Compare `(2s).choose s` with `2^(2s) / (2s + 1)`.
  set C : ℕ := (2 * s).choose s
  have hmid : 2 ^ (2 * s) ≤ (2 * s + 1) * C := by
    calc
      2 ^ (2 * s) = ∑ k ∈ Finset.range (2 * s + 1), (2 * s).choose k :=
        (Nat.sum_range_choose (2 * s)).symm
      _ ≤ ∑ _k ∈ Finset.range (2 * s + 1), C := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hmid_eq : (2 * s) / 2 = s := by omega
        simpa [C, hmid_eq] using k.choose_le_middle (2 * s)
      _ = (2 * s + 1) * C := by simp
  have hC_ge : (2 : ℝ) ^ (2 * s) / ((2 : ℝ) * (s : ℝ) + 1) ≤ (C : ℝ) := by
    have hpos_den : (0 : ℝ) < (2 : ℝ) * (s : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos_den]
    have hcast : ((2 : ℝ) ^ (2 * s)) ≤ (((2 * s + 1) * C : ℕ) : ℝ) := by exact_mod_cast hmid
    push_cast at hcast
    linarith
  have hC_gt_two : (2 : ℝ) < (C : ℝ) := by
    have hsq_gt : (4 : ℝ) < ((2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1)) ^ 2 := by
      have : (0 : ℝ) ≤ max K 0 := le_max_right K 0
      linarith
    have hpos_q : 0 < (2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1) := by positivity
    have hgt2 : 2 < (2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1) := by nlinarith
    have hpow2 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 * s) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hle_q : (2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1) ≤
        (2 : ℝ) ^ (2 * s) / ((2 : ℝ) * (s : ℝ) + 1) :=
      div_le_div_of_nonneg_right hpow2 (by positivity)
    linarith
  have hC_nat_ge1 : 1 ≤ C := by
    have : (2 : ℝ) < (C : ℝ) := hC_gt_two
    exact_mod_cast (show 1 ≤ C by
      by_contra hlt
      have hC0 : C = 0 := by omega
      rw [hC0] at this
      norm_num at this)
  have hsymm_real : (C : ℝ) * ((C : ℝ) - 1) ≤ 2 * (closeDivisorPairCount M : ℝ) := by
    have h1 : (C * (C - 1) : ℕ) ≤ 2 * closeDivisorPairCount M := by
      rwa [← symmCloseDivisorPairCount_eq_two_mul]
    have h2 : ((C * (C - 1) : ℕ) : ℝ) ≤ ((2 * closeDivisorPairCount M : ℕ) : ℝ) := by
      exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_sub hC_nat_ge1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h2
  refine ⟨M, hM2, ?_⟩
  rw [htauM]
  push_cast
  -- Notice `C ≥ 2^(2s)/(2s+1) = 2^s * (2^s/(2s+1))`, while `hsK` says `(2^s/(2s+1))^2 > 2 max K 0 + 4`.
  set Q : ℝ := (2 : ℝ) ^ s / ((2 : ℝ) * (s : ℝ) + 1)
  have hQ_pos : 0 < Q := by positivity
  have hC_ge_Q : (2 : ℝ) ^ s * Q ≤ (C : ℝ) := by
    have heq : (2 : ℝ) ^ (2 * s) / ((2 : ℝ) * (s : ℝ) + 1) = (2 : ℝ) ^ s * Q := by
      dsimp [Q]
      rw [show 2 * s = s + s by omega, pow_add]
      ring
    linarith
  have h2s_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    have h := pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two hs1
    simpa using h
  have hQ_gt2 : 2 < Q := by
    have h4 : 4 < Q ^ 2 := by
      have : (0 : ℝ) ≤ max K 0 := le_max_right K 0
      linarith
    by_contra hle
    push Not at hle
    nlinarith [hQ_pos, hle, h4]
  have hC_sub : (2 : ℝ) ^ s * Q / 2 ≤ (C : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ s * Q := by nlinarith
    linarith
  have hprod_lb : (2 : ℝ) ^ (2 * s) * (Q ^ 2 / 2) ≤ (C : ℝ) * ((C : ℝ) - 1) := by
    have hmul : ((2 : ℝ) ^ s * Q) * ((2 : ℝ) ^ s * Q / 2) ≤ (C : ℝ) * ((C : ℝ) - 1) :=
      mul_le_mul hC_ge_Q hC_sub (by positivity) (by positivity)
    have heq : ((2 : ℝ) ^ s * Q) * ((2 : ℝ) ^ s * Q / 2) = (2 : ℝ) ^ (2 * s) * (Q ^ 2 / 2) := by
      rw [show 2 * s = s + s by omega, pow_add]
      ring
    linarith
  have hK_le : K ≤ max K 0 := le_max_left K 0
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
  have hstrict : 2 * (K * (2 : ℝ) ^ (2 * s)) < (2 : ℝ) ^ (2 * s) * (Q ^ 2 / 2) := by
    have hK_lt : 4 * K < Q ^ 2 := by linarith [hsK, hK_le]
    nlinarith
  linarith

end JSP000364
