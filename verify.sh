#!/usr/bin/env bash
set -euo pipefail

lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
goals=(
  collapse binary_collapse closed_collapse typability_iff typability_iff_at collapse_at_order
  endomorphism_separation witness_exact_order witness_order_zero strict_hierarchy strict_omega
  endOmega_iff Steps.chain_normal iterates_typable Ranked.active_prefix Ranked.active_parameter
  Ranked.active_domain Spine.conv_iff_nf height_one_iff example_shape uniform_iteration
  exact_height_bounds height_separation height_loglog Matrix.threshold Matrix.square_iff_one
  TwoExample.DDK Ranked.no_DDK TwoRigid.no_DDK one_projection_iff first_jump
)
for goal in "${goals[@]}"; do
  grep -Fxq "FomegaCollapse.$goal" .lake/roots
done
lake env leanexport FomegaCollapse -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
