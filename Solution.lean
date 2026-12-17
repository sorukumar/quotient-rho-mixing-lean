/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import QuotientRhoMixing.Defs
public import QuotientRhoMixing.M1_QuotientSpectral
public import QuotientRhoMixing.M2_BiasAndObstructions
public import QuotientRhoMixing.M3_BoundedIndepAndTrails
public import QuotientRhoMixing.M4_StandardModelCollision

/-!
# Complete Machine-Checked Proofs for `quotient-rho-mixing-lean`

Publicly exposes all nine frozen theorems from `Challenge.lean` across Milestones M1–M4 with
complete kernel-checked proofs containing no placeholders or unverified reductions, relying strictly
on standard foundations (`propext`, `Classical.choice`, `Quot.sound`):

- **M1 (`QuotientRhoMixing.M1_QuotientSpectral`):**
  1. `QuotientRhoMixing.quotient_operator_identities`
  2. `QuotientRhoMixing.universal_section_quotient_contraction`
  3. `QuotientRhoMixing.quotient_mixing_and_stationary_chi2`
- **M2 (`QuotientRhoMixing.M2_BiasAndObstructions`):**
  4. `QuotientRhoMixing.min_rep_continuum_ramp_and_zero_indegree`
  5. `QuotientRhoMixing.obstruction_fruitless_cycles_and_m3_trap`
- **M3 (`QuotientRhoMixing.M3_BoundedIndepAndTrails`):**
  6. `QuotientRhoMixing.gf2_poly_twise_indep_and_qtrail_equiv`
  7. `QuotientRhoMixing.trail_survival_truncation_and_bonferroni`
- **M4 (`QuotientRhoMixing.M4_StandardModelCollision`):**
  8. `QuotientRhoMixing.standard_model_multitrail_quotient_rho`
  9. `QuotientRhoMixing.standard_model_dp_quotient_rho`
-/
