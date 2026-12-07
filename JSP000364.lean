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
public import JSP000364.Main

/-!
# Root Module for `JSP-000364` (Erdős Problem #449)

Re-exports the complete `sorry`-free, standard-axiom-only Lean 4 (`v4.36.0`) formalization
resolving Erdős Problem #449 (`JSP-000364`):
* `Erdos449.erdos_449` / `JSP000364.erdos_449`
* `Erdos449.erdos_449.variants.positive_density` /
  `JSP000364.lowerDensity_closeDivisorPairCount_gt_pos`
* `JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt`
* `JSP000364.erdos_449_symmetric` and `JSP000364.divisorCount_sq_le_occupiedDyadicBlockCount_mul`
-/

@[expose] public section

/-- info: 'Erdos449.erdos_449' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos449.erdos_449

/-- info: 'Erdos449.erdos_449.variants.positive_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos449.erdos_449.variants.positive_density

/--
info: 'JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JSP000364.exists_hasPosDensity_subset_closeDivisorPairCount_gt

/-- info: 'JSP000364.erdos_449_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000364.erdos_449_symmetric
