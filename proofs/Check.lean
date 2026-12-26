import IsnProofs

-- Expected dependencies: at most propext, Classical.choice and Quot.sound.

-- VIII.A
#print axioms Isn.winner_eq_coe
#print axioms Isn.winner_eq_bot
#print axioms Isn.Query.body_take
#print axioms Isn.mem_flat

-- VIII.B
#print axioms Isn.coverSet_empty_or_unique_max
#print axioms Isn.Read.det
#print axioms Isn.Read.supplier
#print axioms Isn.blockRead_one_per_key
#print axioms Isn.blockRead_gap

-- VIII.C
#print axioms Isn.swap_same_entry
#print axioms Isn.swap_read
#print axioms Isn.swap_read_symm
#print axioms Isn.swap_reads_iff
#print axioms Isn.perm_reads_iff
#print axioms Isn.ParentCounterexample.parent_disjoint_not_sufficient
#print axioms Isn.swap_blockRead

-- VIII.D
#print axioms Isn.child_value_inside
#print axioms Isn.containment

-- VIII.E
#print axioms Isn.winner_layer
#print axioms Isn.layer_same_entry
#print axioms Isn.layer_read
#print axioms Isn.layers_assoc
#print axioms Isn.flat_winner_layer

-- VIII.F
#print axioms Isn.infinite_end
#print axioms Isn.infinite_end_needed
#print axioms Isn.whole_span
#print axioms Isn.point_scope
#print axioms Isn.named_constant
#print axioms Isn.wrapper_blockRead
#print axioms Isn.wrapper_needed
#print axioms Isn.Merge.merge_reads_iff
#print axioms Isn.self_read_needed
#print axioms Isn.progress_needed
#print axioms Isn.progress_through_call
#print axioms Isn.adjacency_needed

-- VIII.H
#print axioms Isn.comparisons_exact_iff

-- VIII.J
#print axioms Isn.checks_anchor
#print axioms Isn.EScope.eval_inter
#print axioms Isn.pieces

-- VIII.G
#print axioms Isn.terminates
#print axioms Isn.chain_bound
#print axioms Isn.MemoCounterexample.distinct_query_counterexample
#print axioms Isn.m_never
#print axioms Isn.x_never

-- VIII.I
#print axioms Isn.TwoCounters.simulation
#print axioms Isn.TwoCounters.probe_noval_iff
#print axioms Isn.TwoCounters.probe_ever_noval_iff
