import MathDiscovery.CommutatorNand
import MathDiscovery.ExactEpiReduction
import MathDiscovery.GroupMaps.Abelian
import MathDiscovery.GroupMaps.AbelianImages
import MathDiscovery.GroupMaps.AbelianSmith
import MathDiscovery.GroupMaps.Binary
import MathDiscovery.GroupMaps.Bits
import MathDiscovery.GroupMaps.Boolean
import MathDiscovery.GroupMaps.Circuit
import MathDiscovery.GroupMaps.Classification
import MathDiscovery.GroupMaps.Code
import MathDiscovery.GroupMaps.Core
import MathDiscovery.GroupMaps.Counting
import MathDiscovery.GroupMaps.Decision.Agreement
import MathDiscovery.GroupMaps.Decision.Costs
import MathDiscovery.GroupMaps.Decision.Epi
import MathDiscovery.GroupMaps.Decision.EpiPresentation
import MathDiscovery.GroupMaps.Decision.Growth
import MathDiscovery.GroupMaps.Decision.Output
import MathDiscovery.GroupMaps.Decision.Promise
import MathDiscovery.GroupMaps.Decision.SATPres
import MathDiscovery.GroupMaps.Decision.SATResult
import MathDiscovery.GroupMaps.Decision.Solvable
import MathDiscovery.GroupMaps.Decision.SparseDecision
import MathDiscovery.GroupMaps.Easy
import MathDiscovery.GroupMaps.Endpoints
import MathDiscovery.GroupMaps.Filter
import MathDiscovery.GroupMaps.Literal
import MathDiscovery.GroupMaps.Machine.AbelianTime
import MathDiscovery.GroupMaps.Machine.Assembly
import MathDiscovery.GroupMaps.Machine.Blocks
import MathDiscovery.GroupMaps.Machine.Bounds
import MathDiscovery.GroupMaps.Machine.Branch
import MathDiscovery.GroupMaps.Machine.CheckMachine
import MathDiscovery.GroupMaps.Machine.CheckPaths
import MathDiscovery.GroupMaps.Machine.Clock
import MathDiscovery.GroupMaps.Machine.Columns
import MathDiscovery.GroupMaps.Machine.Compile
import MathDiscovery.GroupMaps.Machine.CountingTime
import MathDiscovery.GroupMaps.Machine.DecisionTime
import MathDiscovery.GroupMaps.Machine.Decode
import MathDiscovery.GroupMaps.Machine.DecodeBuilder
import MathDiscovery.GroupMaps.Machine.DecodeCarry
import MathDiscovery.GroupMaps.Machine.DecodeExact
import MathDiscovery.GroupMaps.Machine.DecodeLayout
import MathDiscovery.GroupMaps.Machine.DecodeMod
import MathDiscovery.GroupMaps.Machine.DecodeOutput
import MathDiscovery.GroupMaps.Machine.DecodeTapes
import MathDiscovery.GroupMaps.Machine.Digits
import MathDiscovery.GroupMaps.Machine.Direct
import MathDiscovery.GroupMaps.Machine.Encode
import MathDiscovery.GroupMaps.Machine.Generate
import MathDiscovery.GroupMaps.Machine.Laws
import MathDiscovery.GroupMaps.Machine.LawsRows
import MathDiscovery.GroupMaps.Machine.LawsScan
import MathDiscovery.GroupMaps.Machine.LawsWords
import MathDiscovery.GroupMaps.Machine.Lift
import MathDiscovery.GroupMaps.Machine.LocalComplete
import MathDiscovery.GroupMaps.Machine.Parser
import MathDiscovery.GroupMaps.Machine.Pipeline
import MathDiscovery.GroupMaps.Machine.Poly
import MathDiscovery.GroupMaps.Machine.Raw
import MathDiscovery.GroupMaps.Machine.Reader
import MathDiscovery.GroupMaps.Machine.Schedule
import MathDiscovery.GroupMaps.Machine.Simulate
import MathDiscovery.GroupMaps.Machine.Solver
import MathDiscovery.GroupMaps.Machine.SparseBuild
import MathDiscovery.GroupMaps.Machine.SparseBuildScan
import MathDiscovery.GroupMaps.Machine.SparseEval
import MathDiscovery.GroupMaps.Machine.SparseEvalCell
import MathDiscovery.GroupMaps.Machine.SparseEvalRow
import MathDiscovery.GroupMaps.Machine.SparseTime
import MathDiscovery.GroupMaps.Machine.Stack
import MathDiscovery.GroupMaps.Machine.SumBits
import MathDiscovery.GroupMaps.Machine.Tape
import MathDiscovery.GroupMaps.Machine.TapeHistory
import MathDiscovery.GroupMaps.Machine.Thin
import MathDiscovery.GroupMaps.Machine.ThinAssembly
import MathDiscovery.GroupMaps.Machine.ThinBound
import MathDiscovery.GroupMaps.Machine.ThinCount
import MathDiscovery.GroupMaps.Machine.ThinDecision
import MathDiscovery.GroupMaps.Machine.ThinNames
import MathDiscovery.GroupMaps.Machine.ThinPoly
import MathDiscovery.GroupMaps.Machine.ThinSend
import MathDiscovery.GroupMaps.Machine.ThinTemplates
import MathDiscovery.GroupMaps.Machine.Tree
import MathDiscovery.GroupMaps.Machine.Update
import MathDiscovery.GroupMaps.Materialize
import MathDiscovery.GroupMaps.Paths
import MathDiscovery.GroupMaps.Presentation
import MathDiscovery.GroupMaps.PrimePower
import MathDiscovery.GroupMaps.RowKernel
import MathDiscovery.GroupMaps.RowTable
import MathDiscovery.GroupMaps.Rows
import MathDiscovery.GroupMaps.Sparse
import MathDiscovery.GroupMaps.SparseCompile
import MathDiscovery.GroupMaps.SparseCompileWord
import MathDiscovery.GroupMaps.SparseCost
import MathDiscovery.GroupMaps.SparseMaps
import MathDiscovery.GroupMaps.SparsePrograms
import MathDiscovery.GroupMaps.SparseQuadratic
import MathDiscovery.GroupMaps.SparseSix
import MathDiscovery.GroupMaps.SparseWords
import MathDiscovery.GroupMaps.Transfer
import MathDiscovery.GroupMaps.Verifier
import MathDiscovery.GroupMaps.Wires

#print axioms CommutatorNand.nand
#print axioms CommutatorNand.rectangles
#print axioms ExactEpiReduction.quasisimpleEpiCard
#print axioms GroupMaps.Abelian.epi_subtract
#print axioms GroupMaps.Abelian.hom_product_kernels
#print axioms GroupMaps.Abelian.CyclicFactors.count
#print axioms GroupMaps.Abelian.epi_intersections
#print axioms GroupMaps.Abelian.epi_smith
#print axioms GroupMaps.Abelian.cyclic_scalar_count
#print axioms GroupMaps.Abelian.hom_smith
#print axioms GroupMaps.Abelian.rows_iff
#print axioms GroupMaps.Abelian.smith_iff
#print axioms GroupMaps.Abelian.smith_kernel_count
#print axioms GroupMaps.Binary.abelian_spec
#print axioms GroupMaps.Binary.complete
#print axioms GroupMaps.Binary.parse_iff
#print axioms GroupMaps.Binary.residue_spec
#print axioms GroupMaps.Binary.solvable_spec
#print axioms GroupMaps.Binary.sparse_spec
#print axioms GroupMaps.Binary.witness_bounds
#print axioms GroupMaps.Binary.zero_spec
#print axioms GroupMaps.Input.answer
#print axioms GroupMaps.Plan.partial_bits
#print axioms GroupMaps.Plan.scale_bits
#print axioms GroupMaps.wires_le
#print axioms GroupMaps.Formula.cnf_ok
#print axioms GroupMaps.Formula.output_cost
#print axioms GroupMaps.Formula.output_count
#print axioms GroupMaps.Formula.work_cnf
#print axioms GroupMaps.encoded_card
#print axioms GroupMaps.gate_iff
#print axioms GroupMaps.pin_iff
#print axioms GroupMaps.Target.Path.bound
#print axioms GroupMaps.Target.Path.easy
#print axioms GroupMaps.Target.Path.hard
#print axioms GroupMaps.Target.Path.residue
#print axioms GroupMaps.Target.Path.unique
#print axioms GroupMaps.Target.terminates
#print axioms GroupMaps.Code.bounds
#print axioms GroupMaps.Code.reindex
#print axioms GroupMaps.Code.reindex_size
#print axioms GroupMaps.Code.reindex_three
#print axioms GroupMaps.Code.roundtrip
#print axioms GroupMaps.Orbit.epi_vanish
#print axioms GroupMaps.reduce_rigid
#print axioms GroupMaps.rigid_unique
#print axioms GroupMaps.Plan.query_bound
#print axioms GroupMaps.Plan.signed_cnf
#print axioms GroupMaps.epi_zero
#print axioms GroupMaps.exact_reduction
#print axioms GroupMaps.modular_epi
#print axioms GroupMaps.modular_hom
#print axioms GroupMaps.Decision.SAT.prescribed_image
#print axioms GroupMaps.Decision.SAT.stable_term
#print axioms GroupMaps.Decision.Epi.padding_size
#print axioms GroupMaps.Decision.SAT.consistent_iff
#print axioms GroupMaps.Decision.SAT.epi_reduction
#print axioms GroupMaps.Decision.SAT.nontrivial_reduction
#print axioms GroupMaps.Decision.Epi.half_bound
#print axioms GroupMaps.Decision.Epi.presentation_recovery
#print axioms GroupMaps.Decision.SAT.compact_le_depth
#print axioms GroupMaps.Decision.Epi.count_bound
#print axioms GroupMaps.Decision.Epi.one_query
#print axioms GroupMaps.Decision.Promise.dihedral
#print axioms GroupMaps.Decision.Promise.extra_bound
#print axioms GroupMaps.Decision.Promise.extra_length
#print axioms GroupMaps.Decision.Promise.promise_reduction
#print axioms GroupMaps.Decision.Promise.quaternion
#print axioms GroupMaps.Decision.SAT.relators_iff
#print axioms GroupMaps.Decision.SAT.unsat_abelian
#print axioms GroupMaps.Decision.solvable_presentation
#print axioms GroupMaps.Decision.SparseDecision.convert
#print axioms GroupMaps.Decision.SparseDecision.epi
#print axioms GroupMaps.Decision.SparseDecision.nontrivial
#print axioms GroupMaps.Decision.SparseDecision.one_query
#print axioms GroupMaps.Decision.SparseDecision.order_eight
#print axioms GroupMaps.Decision.SparseDecision.pad_tight
#print axioms GroupMaps.Decision.SparseDecision.restricted_epi
#print axioms GroupMaps.Easy.abelian
#print axioms GroupMaps.Easy.modular_epi
#print axioms GroupMaps.Easy.modular_hom
#print axioms GroupMaps.Easy.partial_bits
#print axioms GroupMaps.Easy.solvable
#print axioms GroupMaps.Easy.state_bounds
#print axioms GroupMaps.Endpoints.answer
#print axioms GroupMaps.Endpoints.exact
#print axioms GroupMaps.Endpoints.mod_epi
#print axioms GroupMaps.Endpoints.mod_hom
#print axioms GroupMaps.Endpoints.nontrivial
#print axioms GroupMaps.Endpoints.nontrivial_reduction
#print axioms GroupMaps.Endpoints.onto
#print axioms GroupMaps.Endpoints.onto_reduction
#print axioms GroupMaps.Endpoints.packet_bound
#print axioms GroupMaps.Endpoints.preserved
#print axioms GroupMaps.Endpoints.wire_size
#print axioms GroupMaps.minimal_pins
#print axioms GroupMaps.signed_count
#print axioms GroupMaps.signed_quotient
#print axioms GroupMaps.table_transfer
#print axioms GroupMaps.Input.convert
#print axioms GroupMaps.Network.literal_size
#print axioms GroupMaps.Network.realize
#print axioms GroupMaps.Plan.terms_ok
#print axioms GroupMaps.Plan.terms_size
#print axioms GroupMaps.Machine.Raw.abelian
#print axioms GroupMaps.Machine.Raw.epi_ok
#print axioms GroupMaps.Machine.Raw.fast
#print axioms GroupMaps.Machine.Raw.meaning
#print axioms GroupMaps.Machine.Asm.correct
#print axioms GroupMaps.Machine.Asm.lookup
#print axioms GroupMaps.Machine.Asm.time
#print axioms GroupMaps.Machine.Blocks.build
#print axioms GroupMaps.Machine.Blocks.program_bound
#print axioms GroupMaps.Machine.Branch.observed
#print axioms GroupMaps.Machine.local_front
#print axioms GroupMaps.Machine.tape_inclusion
#print axioms GroupMaps.Machine.Check.Table.choices
#print axioms GroupMaps.Machine.Check.Table.count_bound
#print axioms GroupMaps.Machine.Check.Table.runtime
#print axioms GroupMaps.Machine.Check.accept_packet
#print axioms GroupMaps.Machine.Check.bad
#print axioms GroupMaps.Machine.Check.canonical
#print axioms GroupMaps.Machine.Check.compiled
#print axioms GroupMaps.Machine.Check.counts
#print axioms GroupMaps.Machine.Check.decides
#print axioms GroupMaps.Machine.Check.header_sound
#print axioms GroupMaps.Machine.Check.index_sound
#print axioms GroupMaps.Machine.Check.payload_sound
#print axioms GroupMaps.Machine.Check.sealed
#print axioms GroupMaps.Machine.Check.sound
#print axioms GroupMaps.Machine.Check.valid_history
#print axioms GroupMaps.Machine.Check.verification
#print axioms GroupMaps.Machine.Check.yes_valid
#print axioms GroupMaps.Machine.Check.Table.all_halt
#print axioms GroupMaps.Machine.Check.Table.fill
#print axioms GroupMaps.Machine.Check.Table.path_count
#print axioms GroupMaps.Machine.Check.Table.scan
#print axioms GroupMaps.Machine.Check.Table.unwind
#print axioms GroupMaps.Machine.Check.actual_count
#print axioms GroupMaps.Machine.Check.actual_empty
#print axioms GroupMaps.Machine.Check.membership
#print axioms GroupMaps.Machine.Clock.polynomial
#print axioms GroupMaps.Machine.Clock.read_spec
#print axioms GroupMaps.Machine.Screen.history
#print axioms GroupMaps.Machine.Screen.membership
#print axioms GroupMaps.Machine.Screen.step
#print axioms GroupMaps.Machine.Blocks.polynomial
#print axioms GroupMaps.Machine.Blocks.uniform
#print axioms GroupMaps.Machine.Tape.TM.faithful
#print axioms GroupMaps.Machine.Tape.TM.machine_to_circuit
#print axioms GroupMaps.Machine.Builder.prepared
#print axioms GroupMaps.Machine.Hard.exact
#print axioms GroupMaps.Machine.Hard.mod_epi
#print axioms GroupMaps.Machine.Hard.mod_hom
#print axioms GroupMaps.Machine.Builder.affordable
#print axioms GroupMaps.Machine.Hard.epi
#print axioms GroupMaps.Machine.Hard.nontrivial
#print axioms GroupMaps.Machine.Decode.digit_value
#print axioms GroupMaps.Machine.Decode.div_invariant
#print axioms GroupMaps.Machine.Decode.div_spec
#print axioms GroupMaps.Machine.Decode.local_div
#print axioms GroupMaps.Machine.Decode.val_add
#print axioms GroupMaps.Machine.Decode.val_lt
#print axioms GroupMaps.Machine.Decode.builder_exact
#print axioms GroupMaps.Machine.Decode.builder_mod
#print axioms GroupMaps.Machine.Decode.add_inv
#print axioms GroupMaps.Machine.Decode.amount_bound
#print axioms GroupMaps.Machine.Decode.carry_step
#print axioms GroupMaps.Machine.Decode.encode_length
#print axioms GroupMaps.Machine.Decode.encode_value
#print axioms GroupMaps.Machine.Decode.flush
#print axioms GroupMaps.Machine.Decode.signed_spec
#print axioms GroupMaps.Machine.Decode.total_encode
#print axioms GroupMaps.Machine.Decode.addition
#print axioms GroupMaps.Machine.Decode.decode_exact
#print axioms GroupMaps.Machine.Decode.div_steps
#print axioms GroupMaps.Machine.Decode.division
#print axioms GroupMaps.Machine.Decode.exact_poly
#print axioms GroupMaps.Machine.Decode.exact_steps
#print axioms GroupMaps.Machine.Decode.flip_steps
#print axioms GroupMaps.Machine.Decode.passes_spec
#print axioms GroupMaps.Machine.Decode.sum_steps
#print axioms GroupMaps.Machine.Decode.answer_lt
#print axioms GroupMaps.Machine.Decode.exact_mono
#print axioms GroupMaps.Machine.Decode.layout_bound
#print axioms GroupMaps.Machine.Decode.layout_exact
#print axioms GroupMaps.Machine.Decode.layout_mod
#print axioms GroupMaps.Machine.Decode.layout_original
#print axioms GroupMaps.Machine.Decode.layout_poly
#print axioms GroupMaps.Machine.Decode.width_poly
#print axioms GroupMaps.Machine.Decode.decode_mod
#print axioms GroupMaps.Machine.Decode.mod_poly
#print axioms GroupMaps.Machine.Decode.modular_steps
#print axioms GroupMaps.Machine.Decode.read_steps
#print axioms GroupMaps.Machine.Decode.scale_steps
#print axioms GroupMaps.Machine.Decode.canonical_cons
#print axioms GroupMaps.Machine.Decode.clock_poly
#print axioms GroupMaps.Machine.Decode.exact_binary
#print axioms GroupMaps.Machine.Decode.exact_length
#print axioms GroupMaps.Machine.Decode.output_scan
#print axioms GroupMaps.Machine.Decode.output_send
#print axioms GroupMaps.Machine.Decode.output_steps
#print axioms GroupMaps.Machine.Decode.passes_length
#print axioms GroupMaps.Machine.Decode.align
#print axioms GroupMaps.Machine.Decode.canonical_exact
#print axioms GroupMaps.Machine.Decode.canonical_length
#print axioms GroupMaps.Machine.Decode.canonical_mod
#print axioms GroupMaps.Machine.Decode.canonical_value
#print axioms GroupMaps.Machine.Decode.exact_tapes
#print axioms GroupMaps.Machine.Decode.gather
#print axioms GroupMaps.Machine.Decode.mod_tapes
#print axioms GroupMaps.Machine.Decode.put
#print axioms GroupMaps.Machine.Digits.divide_spec
#print axioms GroupMaps.Machine.Digits.start_spec
#print axioms GroupMaps.Machine.Direct.exact
#print axioms GroupMaps.Machine.Direct.output
#print axioms GroupMaps.Machine.Direct.polynomial
#print axioms GroupMaps.Machine.Encode.compile_eq
#print axioms GroupMaps.Machine.Encode.compile_spec
#print axioms GroupMaps.Machine.Encode.copy
#print axioms GroupMaps.Machine.Encode.polynomial
#print axioms GroupMaps.Machine.Encode.queue_bound
#print axioms GroupMaps.Machine.Encode.runtime
#print axioms GroupMaps.Machine.Encode.storage_bound
#print axioms GroupMaps.Machine.Blocks.source_spec
#print axioms GroupMaps.Machine.Tree.print_spec
#print axioms GroupMaps.Machine.Laws.compile_ok
#print axioms GroupMaps.Machine.Laws.epi
#print axioms GroupMaps.Machine.Laws.generate_ok
#print axioms GroupMaps.Machine.Laws.nontrivial
#print axioms GroupMaps.Machine.Laws.poly_cost
#print axioms GroupMaps.Machine.Laws.poly_output
#print axioms GroupMaps.Machine.Laws.probes_full
#print axioms GroupMaps.Machine.Laws.rows_full
#print axioms GroupMaps.Machine.Laws.rows_length
#print axioms GroupMaps.Machine.Laws.dictionary_ok
#print axioms GroupMaps.Machine.Laws.rowTable_ok
#print axioms GroupMaps.Machine.Laws.sweep_ok
#print axioms GroupMaps.Machine.Laws.write_ok
#print axioms GroupMaps.Machine.Laws.emit_short
#print axioms GroupMaps.Machine.Laws.words_ok
#print axioms GroupMaps.Machine.Linear.cap_exists
#print axioms GroupMaps.Machine.Linear.express_spec
#print axioms GroupMaps.Machine.Linear.mask_spec
#print axioms GroupMaps.Machine.Linear.seek_spec
#print axioms GroupMaps.Machine.LocalComplete.epi
#print axioms GroupMaps.Machine.LocalComplete.exact
#print axioms GroupMaps.Machine.LocalComplete.mod_epi
#print axioms GroupMaps.Machine.LocalComplete.mod_hom
#print axioms GroupMaps.Machine.LocalComplete.nontrivial
#print axioms GroupMaps.Machine.Parser.fast
#print axioms GroupMaps.Machine.Parser.size_ok
#print axioms GroupMaps.Machine.Blocks.run_eq
#print axioms GroupMaps.Machine.Builder.costs
#print axioms GroupMaps.Machine.Builder.fast
#print axioms GroupMaps.Machine.fronts
#print axioms GroupMaps.Machine.Poly.bound
#print axioms GroupMaps.Machine.Raw.residue
#print axioms GroupMaps.Machine.Raw.run
#print axioms GroupMaps.Machine.Raw.solvable
#print axioms GroupMaps.Machine.Raw.zero
#print axioms GroupMaps.Machine.Reader.letters_spec
#print axioms GroupMaps.Machine.Reader.polynomial
#print axioms GroupMaps.Machine.Reader.result
#print axioms GroupMaps.Machine.Reader.rows_spec
#print axioms GroupMaps.Machine.Blocks.gate_count
#print axioms GroupMaps.Machine.Blocks.rows
#print axioms GroupMaps.Machine.Blocks.simulate
#print axioms GroupMaps.Machine.Simulate.language_iff_decisionClass
#print axioms GroupMaps.Machine.Simulate.local_to_tape
#print axioms GroupMaps.Machine.Simulate.modular_iff_modClass
#print axioms GroupMaps.Machine.Simulate.one_tape_complete_all_six
#print axioms GroupMaps.Machine.Simulate.pathFunction_iff_localCount
#print axioms GroupMaps.Machine.Linear.evaluation
#print axioms GroupMaps.Machine.Linear.iteration
#print axioms GroupMaps.Machine.Linear.polynomial
#print axioms GroupMaps.Machine.SparseBuild.compile_eq
#print axioms GroupMaps.Machine.SparseBuild.compile_time
#print axioms GroupMaps.Machine.SparseBuild.emitted
#print axioms GroupMaps.Machine.SparseBuild.fast
#print axioms GroupMaps.Machine.SparseBuild.phase_le
#print axioms GroupMaps.Machine.SparseBuild.polynomial
#print axioms GroupMaps.Machine.SparseBuild.trim_ok
#print axioms GroupMaps.Machine.SparseBuild.check_ok
#print axioms GroupMaps.Machine.SparseBuild.chord_le
#print axioms GroupMaps.Machine.SparseBuild.cuts_le
#print axioms GroupMaps.Machine.SparseBuild.enumerate_le
#print axioms GroupMaps.Machine.SparseBuild.pairs_le
#print axioms GroupMaps.Machine.SparseBuild.pin_le
#print axioms GroupMaps.Machine.SparseEval.bins
#print axioms GroupMaps.Machine.SparseEval.execute_spec
#print axioms GroupMaps.Machine.SparseEval.init_spec
#print axioms GroupMaps.Machine.SparseEval.poly_start
#print axioms GroupMaps.Machine.SparseEval.poly_width
#print axioms GroupMaps.Machine.SparseEval.polynomial
#print axioms GroupMaps.Machine.SparseEval.spec
#print axioms GroupMaps.Machine.SparseEval.accumulated
#print axioms GroupMaps.Machine.SparseEval.cell_spec
#print axioms GroupMaps.Machine.SparseEval.row_spec
#print axioms GroupMaps.Machine.SparseEval.build_steps
#print axioms GroupMaps.Machine.SparseEval.coord_sum
#print axioms GroupMaps.Machine.SparseEval.keys_length
#print axioms GroupMaps.Machine.SparseEval.keys_value
#print axioms GroupMaps.Machine.SparseEval.read_build
#print axioms GroupMaps.Machine.SparseTime.elapsed_fast
#print axioms GroupMaps.Machine.SparseTime.evaluate_eq
#print axioms GroupMaps.Machine.SparseTime.fast
#print axioms GroupMaps.Machine.SparseTime.meaning
#print axioms GroupMaps.Machine.SparseTime.prepare_eq
#print axioms GroupMaps.Machine.SparseTime.prepare_fast
#print axioms GroupMaps.Machine.SparseTime.run
#print axioms GroupMaps.Machine.SparseTime.sample_bound
#print axioms GroupMaps.Machine.SparseTime.six
#print axioms GroupMaps.Machine.SparseTime.widths
#print axioms GroupMaps.Machine.Stack.base
#print axioms GroupMaps.Machine.Stack.effects
#print axioms GroupMaps.Machine.Stack.push_top
#print axioms GroupMaps.Machine.SumBits.add_spec
#print axioms GroupMaps.Machine.SumBits.pass_spec
#print axioms GroupMaps.Machine.SumBits.polynomial
#print axioms GroupMaps.Machine.SumBits.polynomial₂
#print axioms GroupMaps.Machine.SumBits.sub_spec
#print axioms GroupMaps.Machine.SumBits.sum_spec
#print axioms GroupMaps.Machine.SumBits.totals_spec
#print axioms GroupMaps.Machine.Tape.TM.clocked
#print axioms GroupMaps.Machine.Tape.TM.count_histories
#print axioms GroupMaps.Machine.Tape.TM.paths_bound
#print axioms GroupMaps.Machine.Tape.TM.paths_eq
#print axioms GroupMaps.Machine.Tape.TM.paths_positive
#print axioms GroupMaps.Machine.Tape.TM.row_correct
#print axioms GroupMaps.Machine.Tape.TM.start_read
#print axioms GroupMaps.Machine.Tape.TM.branch_count
#print axioms GroupMaps.Machine.Tape.TM.canonical
#print axioms GroupMaps.Machine.Tape.TM.extract_bijective
#print axioms GroupMaps.Machine.Tape.TM.support
#print axioms GroupMaps.Machine.Thin.spec
#print axioms GroupMaps.Machine.Thin.step_ok
#print axioms GroupMaps.Machine.Thin.Layout.answer
#print axioms GroupMaps.Machine.Thin.Layout.assembled
#print axioms GroupMaps.Machine.Thin.Layout.exact
#print axioms GroupMaps.Machine.Thin.Layout.modular
#print axioms GroupMaps.Machine.Thin.Layout.original
#print axioms GroupMaps.Machine.Thin.Layout.requests
#print axioms GroupMaps.Machine.Thin.Layout.polynomial
#print axioms GroupMaps.Machine.Thin.Layout.proper
#print axioms GroupMaps.Machine.Thin.ask_cost
#print axioms GroupMaps.Machine.Thin.exact_paths
#print axioms GroupMaps.Machine.Thin.mod_paths
#print axioms GroupMaps.Machine.Thin.original_paths
#print axioms GroupMaps.Machine.Thin.query_ok
#print axioms GroupMaps.Machine.Thin.epi
#print axioms GroupMaps.Machine.Thin.nontrivial
#print axioms GroupMaps.Machine.Thin.restricted_epi
#print axioms GroupMaps.Machine.Thin.fromList_ok
#print axioms GroupMaps.Machine.Thin.relations
#print axioms GroupMaps.Machine.Thin.rows
#print axioms GroupMaps.Machine.Thin.family_cost
#print axioms GroupMaps.Machine.Thin.poly_arity
#print axioms GroupMaps.Machine.Thin.poly_family
#print axioms GroupMaps.Machine.Thin.uniform
#print axioms GroupMaps.Machine.Thin.agreement
#print axioms GroupMaps.Machine.Thin.convert
#print axioms GroupMaps.Machine.Thin.emit_ok
#print axioms GroupMaps.Machine.Thin.send_spec
#print axioms GroupMaps.Machine.Thin.Layout.raw_ok
#print axioms GroupMaps.Machine.Thin.Layout.raw_size
#print axioms GroupMaps.Machine.Thin.Layout.template_ok
#print axioms GroupMaps.Machine.Stack.more
#print axioms GroupMaps.Machine.Tree.consistent
#print axioms GroupMaps.Machine.Tree.correct
#print axioms GroupMaps.Machine.Tree.represent
#print axioms GroupMaps.Machine.Linear.block_ok
#print axioms GroupMaps.Machine.Linear.cell_ok
#print axioms GroupMaps.Row.materialize_eq
#print axioms GroupMaps.Row.space
#print axioms GroupMaps.Paths.Circuit.bit_length
#print axioms GroupMaps.Paths.Circuit.cost
#print axioms GroupMaps.Paths.Circuit.parsimonious
#print axioms GroupMaps.Paths.Message.injective
#print axioms GroupMaps.Paths.exact_paths
#print axioms GroupMaps.Paths.modular_all_paths
#print axioms GroupMaps.Paths.modular_onto_paths
#print axioms GroupMaps.Paths.nontrivial_paths
#print axioms GroupMaps.Paths.onto_paths
#print axioms GroupMaps.Paths.restricted_paths
#print axioms GroupMaps.Network.law_length
#print axioms GroupMaps.Network.laws_iff
#print axioms GroupMaps.Network.pins_count
#print axioms GroupMaps.Network.slot_count
#print axioms GroupMaps.PrimePower.A4_prime_power_jump_mod16
#print axioms GroupMaps.PrimePower.D8_divides_epi
#print axioms GroupMaps.PrimePower.D8_prime_power_tractable
#print axioms GroupMaps.PrimePower.Dic3_divides_epi
#print axioms GroupMaps.PrimePower.Q8_divides_epi
#print axioms GroupMaps.PrimePower.Q8_prime_power_tractable
#print axioms GroupMaps.PrimePower.S3_prime_power_jump_mod4
#print axioms GroupMaps.PrimePower.S3_prime_power_jump_mod9
#print axioms GroupMaps.PrimePower.S3xC2_epi_two_query_identity
#print axioms GroupMaps.PrimePower.S3xC2_hom_tractability_bound
#print axioms GroupMaps.PrimePower.S3xC2_subgroup_identity
#print axioms GroupMaps.PrimePower.S3xC3_hom_jump_mod9
#print axioms GroupMaps.PrimePower.central_p_divides_hom
#print axioms GroupMaps.PrimePower.central_p_extension_hom_mod_bound
#print axioms GroupMaps.PrimePower.central_p_hom_mod_eq_zero
#print axioms GroupMaps.PrimePower.frattini_central_divides_epi
#print axioms GroupMaps.PrimePower.nonabelian_pgroup_divides_epi
#print axioms GroupMaps.PrimePower.nonabelian_pgroup_frattini_central
#print axioms GroupMaps.PrimePower.pgroup_hom_card_le_pow
#print axioms GroupMaps.PrimePower.prime_power_jump
#print axioms GroupMaps.PrimePower.prime_power_jump_network
#print axioms GroupMaps.PrimePower.prime_power_p_group_hom_mod_tractable
#print axioms GroupMaps.PrimePower.reverse_separation_S3xC2
#print axioms GroupMaps.PrimePower.semidirect_hom_fiber_decomposition
#print axioms GroupMaps.Row.count_step
#print axioms GroupMaps.Row.span_tighten
#print axioms GroupMaps.Row.width
#print axioms GroupMaps.Row.length_vals
#print axioms GroupMaps.Row.precompute
#print axioms GroupMaps.Row.section_ok
#print axioms GroupMaps.Row.values_iff
#print axioms GroupMaps.Row.invariant
#print axioms GroupMaps.Row.solve
#print axioms GroupMaps.Sparse.sparse_presentation
#print axioms GroupMaps.Sparse.Compiler.count
#print axioms GroupMaps.Sparse.Compiler.intervals_bound
#print axioms GroupMaps.Sparse.tabulated_count
#print axioms GroupMaps.Sparse.Same.maps
#print axioms GroupMaps.Sparse.sparse_hom
#print axioms GroupMaps.Sparse.sparse_count
#print axioms GroupMaps.Sparse.crossing_update
#print axioms GroupMaps.Sparse.Compiler.six
#print axioms GroupMaps.Sparse.paired_program
#print axioms GroupMaps.Network.signed_presentation
#print axioms GroupMaps.Plan.queries
#print axioms GroupMaps.Plan.recover_exact
#print axioms GroupMaps.Plan.recover_mod
#print axioms GroupMaps.Plan.recover_original
#print axioms GroupMaps.plan_exact
#print axioms GroupMaps.plan_mod
#print axioms GroupMaps.Verifier.accepts_iff
#print axioms GroupMaps.Verifier.bit_simulation
#print axioms GroupMaps.Verifier.compile_count
#print axioms GroupMaps.Verifier.compile_decision
#print axioms GroupMaps.Verifier.description_bound
#print axioms GroupMaps.Verifier.description_cost
#print axioms GroupMaps.Verifier.map_bits
#print axioms GroupMaps.Verifier.residues
#print axioms GroupMaps.Verifier.verifier_spec
#print axioms GroupMaps.balanced_of_powers
#print axioms GroupMaps.commute_pow_iff_of_coprime_aut
#print axioms GroupMaps.exists_wire_parameters_mod
#print axioms GroupMaps.exists_wires
#print axioms GroupMaps.exists_wires_mod
#print axioms GroupMaps.wireWeight_pos
#print axioms GroupMaps.wireWeight_unit
