import FomegaCollapse

/- Collapse -/

#print FomegaCollapse.Tm
#print FomegaCollapse.Kind
#print FomegaCollapse.Con
#print FomegaCollapse.Con.Conv
#print FomegaCollapse.Omega
#print FomegaCollapse.Ty
#print FomegaCollapse.Has
#print FomegaCollapse.Target.OnlyBase
#print FomegaCollapse.Target.Binary
#print FomegaCollapse.Target.Pick
#print FomegaCollapse.Target.Mini
#print FomegaCollapse.OmegaTypable
#print FomegaCollapse.BinaryTypable
#print FomegaCollapse.Con.Fits
#print FomegaCollapse.Ranked
#print FomegaCollapse.TypAt

#check FomegaCollapse.binary_collapse
#check FomegaCollapse.collapse
#check FomegaCollapse.closed_collapse
#check FomegaCollapse.typability_iff
#check FomegaCollapse.typability_iff_at
#check FomegaCollapse.collapse_at_order

#print axioms FomegaCollapse.binary_collapse
#print axioms FomegaCollapse.collapse
#print axioms FomegaCollapse.closed_collapse
#print axioms FomegaCollapse.typability_iff
#print axioms FomegaCollapse.typability_iff_at
#print axioms FomegaCollapse.collapse_at_order

/- Endomorphism types and iteration -/

#print FomegaCollapse.EndAt
#print FomegaCollapse.EndOmega
#print FomegaCollapse.Tm.Below
#print FomegaCollapse.Tm.Normal
#print FomegaCollapse.Tm.D
#print FomegaCollapse.Tm.K
#print FomegaCollapse.Tm.seed
#print FomegaCollapse.Tm.square
#print FomegaCollapse.Tm.tail
#print FomegaCollapse.Tm.witness
#print FomegaCollapse.Tm.num
#print FomegaCollapse.Ranked.LivePrefix

#check FomegaCollapse.endomorphism_separation
#check FomegaCollapse.witness_exact_order
#check FomegaCollapse.witness_order_zero
#check FomegaCollapse.strict_hierarchy
#check FomegaCollapse.strict_omega
#check FomegaCollapse.endOmega_iff
#check FomegaCollapse.Steps.chain_normal
#check FomegaCollapse.iterates_typable
#check FomegaCollapse.Ranked.active_prefix
#check FomegaCollapse.Ranked.active_parameter
#check FomegaCollapse.Ranked.active_domain

#print axioms FomegaCollapse.endomorphism_separation
#print axioms FomegaCollapse.witness_exact_order
#print axioms FomegaCollapse.witness_order_zero
#print axioms FomegaCollapse.strict_hierarchy
#print axioms FomegaCollapse.strict_omega
#print axioms FomegaCollapse.endOmega_iff
#print axioms FomegaCollapse.Steps.chain_normal
#print axioms FomegaCollapse.iterates_typable
#print axioms FomegaCollapse.Ranked.active_prefix
#print axioms FomegaCollapse.Ranked.active_parameter
#print axioms FomegaCollapse.Ranked.active_domain

/- Maximum height of judgment types -/

#print FomegaCollapse.Con.treeHeight
#print FomegaCollapse.normalHeight
#print FomegaCollapse.Measured
#print FomegaCollapse.HeightAt
#print FomegaCollapse.LeastHeight
#print FomegaCollapse.exampleAt
#print FomegaCollapse.BHas
#print FomegaCollapse.Ty.ht

#check FomegaCollapse.Spine.conv_iff_nf
#check FomegaCollapse.height_one_iff
#check FomegaCollapse.example_shape
#check FomegaCollapse.uniform_iteration
#check FomegaCollapse.exact_height_bounds
#check FomegaCollapse.height_separation
#check FomegaCollapse.height_loglog

#print axioms FomegaCollapse.Spine.conv_iff_nf
#print axioms FomegaCollapse.height_one_iff
#print axioms FomegaCollapse.example_shape
#print axioms FomegaCollapse.uniform_iteration
#print axioms FomegaCollapse.exact_height_bounds
#print axioms FomegaCollapse.height_separation
#print axioms FomegaCollapse.height_loglog

/- Constructor equations and Church two -/

#print FomegaCollapse.Matrix.Square
#print FomegaCollapse.Target.Proj
#print FomegaCollapse.Target.SingleProjection
#print FomegaCollapse.Simple

#check FomegaCollapse.Matrix.threshold
#check FomegaCollapse.Matrix.square_iff_one
#check FomegaCollapse.TwoExample.DDK
#check FomegaCollapse.Ranked.no_DDK
#check FomegaCollapse.TwoRigid.no_DDK
#check FomegaCollapse.one_projection_iff
#check FomegaCollapse.first_jump

#print axioms FomegaCollapse.Matrix.threshold
#print axioms FomegaCollapse.Matrix.square_iff_one
#print axioms FomegaCollapse.TwoExample.DDK
#print axioms FomegaCollapse.Ranked.no_DDK
#print axioms FomegaCollapse.TwoRigid.no_DDK
#print axioms FomegaCollapse.one_projection_iff
#print axioms FomegaCollapse.first_jump
