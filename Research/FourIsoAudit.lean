import FourChecked
import FourBinaryRank
import FourFirstFive
import FourIntersection
import FourResidual
import FourThird
import FourLayerRank
import FourCentral
import FourTwoBelow
import FourLayerGap
import FourBracketRank
import FourTerminalPeel
import FourWeaveIff
import FourBracketPeriod
import FourHalfFlat
import FourOrderFlat
import FourTied
import FourLastSym
import FourFaceSpread
import FourBlockCertificate
import FourTrimCertificate
import FourFaceChain
import FourHighestInner
import FourLayerEnds
import FourMaxSwap
import FourStrictRank
import FourGapRank
import FourRecordRank
import FourJointZero
import FourRimRank
import FourCornerRank
import FourSideBounds
import FourCurvature
import FourClosedShear
import FourPrefixPeaks
import FourPrefixRow
import FourSeriesTable
import FourConstantFace
import FourGridNear
import FourThirdFailure
import FourThirdFaces
import FourWordSystem
import FourPlaneEquivalence
import FourHeadNode
import FourFaceAlternative
import FourBendLeading
import FourLastLetter
import FourEndPeak
import FourStageWeight
import FourHeadThreeEighths
import FourJointNear
import FourSeparateEnd
import FourSquareFixed
import FourSquareBottomLaw
import FourGapDecomposition
import FourBandRadius
import FourReadingSplit
import FourPlaneCrease
import FourAltFirstRow
import FourInteriorLimits
import FourEvenCriterion
import FourGraphCriterion
import FourGraphSymmetry
import FourDoubleRepeat
import FourDoubleReading
import FourDoubleEdge
import FourDoubleBoundary
import FourTripleSpecial
import FourWordCanonical
import FourClosedBalance
import FourEdgeVanishing
import FourClosedDefect
import FourCrownCriterion
import FourCrownThreshold
import FourCrownExample
import FourJointCriterion
import FourWallReduction
import FourReflectCriterion
import FourLayerCriterion
import FourJetCriterion
import FourJetLimit
import FourJetFinite
import FourJetEquality

/-! # Verification entry point for the depth-four isomorphism problem

The isomorphism statement and its linear version are defined in
FourIsoStatement. The unconditional computation in FourChecked
includes every weight through 109 and every odd weight.
-/

namespace TasakaSpec
open TasakaFour

/-- The remaining cases of the linear equivalence have compressed index at least 49. -/
theorem linear_iff_remaining :
    LinearClaim ↔ ∀ n, 49 ≤ n → LieLower n := by
  rw [linear_iff, global_iff_lie_lower]
  constructor
  · exact fun h n _ => h n
  · intro h n
    by_cases hn : 49 ≤ n
    · exact h n hn
    · exact (lower_iff_iso n).mpr (checked (2*n+12) (by omega))

/-- With the already checked small cases, this is the exact dimension
question on the remaining interval for the last maximum. -/
theorem linear_iff_window : LinearClaim ↔ ∀ n, 49 ≤ n →
    Module.finrank ℚ (LinearMap.range (Column.restricted n)) +
    Module.finrank ℚ (LinearMap.ker (Column.restricted n)) = countOOS n := by
  rw [linear_iff_remaining]
  simp_rw [← Column.residual_iff,lower_iff_iso]

theorem iso_of_window_test (h : ∀ n, 49 ≤ n →
    Module.finrank ℚ (LinearMap.ker (Column.restricted n)) ≤ Column.available n) :
    LinearClaim := by
  apply linear_iff_remaining.mpr
  intro n hn
  exact (lower_iff_iso n).mpr (Column.residual_sufficient (by omega) (h n hn))

/-- Equivalent upper bound on the image supported above the cutoff. -/
theorem linear_iff_layer : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.layerRank n ≤ Column.need n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.layer_iff (by omega))

/-- The remaining dimension can be read using only evaluations on
the brackets whose first letter lies above the cutoff. -/
theorem linear_iff_bracket : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.lieLayerRank n ≤ Column.need n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.lie_layer_iff (by omega))

/-- After the endpoint test, every nonzero vector in the remaining
kernel has a representative with a transposition on a maximal face. -/
theorem linear_iff_end : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.endNullity n ≤ Column.endNeed n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.end_iff (by omega))

theorem linear_iff_recovery : LinearClaim ↔ ∀ n, 49 ≤ n →
    Module.finrank ℚ (LinearMap.ker (Column.Recovery.check n)) ≤ countOOS n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun _ =>
    (lower_iff_iso n).trans (Column.Recovery.recovery_iff n)

theorem linear_iff_strict : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.Recovery.strictNullity n ≤ Column.Recovery.strictNeed n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.Recovery.strict_iff (by omega))

/-- The residual after testing separated last maxima can be measured
on the entries with first index a satisfying 3*(a+3)>n. -/
theorem linear_iff_gap : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.Recovery.viewRank n ≤ Column.Recovery.gapNeed n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.Recovery.gap_iff (by omega))

/-- The two upper diagonals and the compressed period measurements
leave only vectors whose third and fourth maxima agree. -/
theorem linear_iff_record : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.Recovery.recordNullity n ≤ Column.Recovery.recordNeed n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.Recovery.record_iff (by omega))

/-- The common test for the last faces leaves an injective
restriction to the positions with first entry strictly above n/3. -/
theorem linear_iff_rim : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.Recovery.highRank n ≤ Column.Recovery.rimNeed n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.Recovery.rim_iff (by omega))

/-- The remaining rank on the first transposition after testing
the three intersections of the top faces. -/
theorem linear_iff_corner : LinearClaim ↔ ∀ n, 49 ≤ n →
    Column.Recovery.skewRank n ≤ Column.Recovery.combinedNeed n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun hn =>
    (lower_iff_iso n).trans (Column.Recovery.corner_iff (by omega))

/-- Exactly split off the part recorded by two commutators. -/
theorem linear_iff_closed : LinearClaim ↔ ∀ n, 49 ≤ n →
    Module.finrank ℚ (Column.Curvature.closedSpace n) + Column.Curvature.crossRank n ≤
      Module.finrank ℚ (lieRelations n) := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun _ =>
    (lower_iff_iso n).trans (Column.Curvature.iso_iff_closed n)

/-- Exact split for all remaining weights. -/
theorem linear_iff_split : LinearClaim ↔ ∀ n, 49 ≤ n →
    EvenRows.Graph.TailTest n ∧ EvenRows.Graph.DoubleTest n := by
  rw [linear_iff_remaining]
  exact forall_congr' fun n => forall_congr' fun _ =>
    (lower_iff_iso n).trans (EvenRows.Graph.iso_split n)

/-- A sufficient route using homogeneous polynomials. This does not assert
that every solution of the polynomial equation lifts to a matrix row. -/
theorem linear_of_tail_and_grade
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → EvenRows.Graph.NoResidue k) : LinearClaim :=
  linear_iff_split.mpr fun n hn => ⟨tail n hn,EvenRows.Graph.double_of_twenty_five high n⟩

theorem linear_failure_sphere (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.SphereFailure := by
  by_cases h : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n
  · right
    rw [linear_iff_remaining] at bad
    push Not at bad
    obtain ⟨n,hn,w⟩ := bad
    rcases EvenRows.Graph.iso_sphere (n:=n) (fun p => w ((lower_iff_iso _).mpr p)) with ⟨v,q,z,a⟩|s
    · exact False.elim (a (h n hn v q z))
    exact s
  push Not at h
  exact Or.inl h

theorem linear_failure_network (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.NetworkFailure :=
  (linear_failure_sphere bad).imp_right EvenRows.Graph.network_of_sphere

theorem linear_failure_boundary (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.BoundaryFailure :=
  (linear_failure_network bad).imp_right EvenRows.Graph.boundary_of_network

theorem linear_failure_triangle (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.TriangleFailure :=
  (linear_failure_boundary bad).imp_right EvenRows.Graph.triangle_of_boundary

theorem linear_of_tail_and_triangle
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → EvenRows.Graph.TriangleTest k) : LinearClaim :=
  linear_iff_split.mpr fun n hn => ⟨tail n hn,EvenRows.Graph.double_of_triangle high n⟩

theorem linear_failure_reflection (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.ReflectionFailure :=
  (linear_failure_triangle bad).imp_right EvenRows.Graph.reflection_of_triangle

theorem linear_of_tail_and_coefficients
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → EvenRows.Graph.CoefficientTest k) : LinearClaim :=
  linear_iff_split.mpr fun n hn => ⟨tail n hn,EvenRows.Graph.double_of_coefficients high n⟩

theorem linear_of_tail_and_reflection
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → ∀ g, EvenRows.Graph.ReflectionTests k g →
      EvenRows.Graph.EdgeOrder.Probe.Elimination.LowBlock k g) : LinearClaim := by
  by_contra bad
  rcases linear_failure_reflection bad with ⟨n,h,u⟩|w
  · exact u (tail n h)
  exact EvenRows.Graph.exclude_reflection high w

theorem linear_failure_layer (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.LayerFailure :=
  (linear_failure_reflection bad).imp_right EvenRows.Graph.layer_of_reflection

theorem linear_of_tail_and_layers
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → EvenRows.Graph.LayerTest k) : LinearClaim :=
  linear_iff_split.mpr fun n hn => ⟨tail n hn,EvenRows.Graph.double_of_layers high n⟩

theorem linear_of_tail_and_local_layers
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → ∀ g, EvenRows.Graph.LayerTests k g →
      EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Combined k g) : LinearClaim := by
  by_contra bad
  rcases linear_failure_layer bad with ⟨n,h,u⟩|w
  · exact u (tail n h)
  exact EvenRows.Graph.exclude_layer high w

theorem linear_failure_jet (bad : ¬LinearClaim) :
    (∃ n, 49 ≤ n ∧ ¬EvenRows.Graph.TailTest n) ∨ EvenRows.Graph.JetFailure :=
  (linear_failure_layer bad).imp_right EvenRows.Graph.jet_of_layer

theorem linear_of_tail_and_jets
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → EvenRows.Graph.JetTest k) : LinearClaim :=
  linear_iff_split.mpr fun n hn => ⟨tail n hn,EvenRows.Graph.double_of_jets high n⟩

theorem linear_of_tail_and_short
    (tail : ∀ n, 49 ≤ n → EvenRows.Graph.TailTest n)
    (high : ∀ k, 25 ≤ k → ∀ A, EvenRows.Graph.JetTests k A →
      EvenRows.Graph.Short k A) : LinearClaim := by
  by_contra bad
  rcases linear_failure_jet bad with ⟨n,h,u⟩|w
  · exact u (tail n h)
  exact EvenRows.Graph.exclude_jet high w

#print axioms TasakaSpec.linear_iff_closed
#print axioms TasakaSpec.linear_iff_end
#print TasakaSpec.IsomorphismAt
#print TasakaSpec.LinearClaim
#check TasakaSpec.checked
#check TasakaSpec.checkedEquiv
#check TasakaSpec.checked_surjective
#check TasakaFour.rank_defect
#check TasakaSpec.linear_iff_remaining
#print axioms TasakaSpec.well_defined
#print axioms TasakaSpec.injective
#print axioms TasakaSpec.iso_iff_brown
#print axioms TasakaSpec.global_iff
#print axioms TasakaSpec.linear_iff
#print axioms TasakaFour.isomorphism_iff_rank
#print axioms TasakaFour.middle_intersection
#print axioms TasakaFour.onto_iff_interior
#print axioms TasakaFour.ThreePair.row_independent
#print axioms TasakaFour.sym_lower
#print axioms TasakaFour.Sym.triple_C
#print axioms TasakaFour.Sym.rank_binary
#print axioms TasakaFour.Sym.binary_sufficient
#print axioms TasakaFour.Column.at_first
#print axioms TasakaFour.Column.at_second
#print axioms TasakaFour.Column.bound_c
#print axioms TasakaFour.Column.bound_b
#print axioms TasakaFour.Column.last_sufficient
#print axioms TasakaFour.Moments.beta_separate
#print axioms TasakaFour.Pascal.independent
#print axioms TasakaFour.Column.bounded_zero
#print axioms TasakaFour.Column.tail_zero
#print axioms TasakaFour.Column.front_boundary
#print axioms TasakaFour.Column.last_face
#print axioms TasakaFour.Column.second_face
#print axioms TasakaFour.Column.third_sym
#print axioms TasakaFour.Column.fits
#print axioms TasakaFour.Column.window_of_failure
#print axioms TasakaFour.Column.residual_lower
#print axioms TasakaFour.Column.window_sufficient
#print axioms TasakaSpec.linear_iff_window
#print axioms TasakaSpec.iso_of_window_test
#print axioms TasakaFour.Column.gap_zero
#print axioms TasakaFour.Column.thin_diagonal
#print axioms TasakaFour.Column.edge_above
#print axioms TasakaFour.Column.edge_zero
#print axioms TasakaFour.Column.one_below
#print axioms TasakaFour.Column.late_diagonal
#print axioms TasakaFour.Column.late_zero
#print axioms TasakaFour.Column.sparse_zero
#print axioms TasakaFour.Column.jump_half
#print axioms TasakaFour.Column.second_recover
#print axioms TasakaFour.Column.recover_faces
#print axioms TasakaFour.Column.face_obstruction
#print axioms TasakaFour.Column.Triple.shift
#print axioms TasakaFour.Column.Triple.comm_zero
#print axioms TasakaFour.Column.Triple.Separated.bounds
#print axioms TasakaFour.Column.Triple.Separated.edge
#print axioms TasakaFour.Column.Triple.separated_zero
#print axioms TasakaFour.Column.top_zero
#print axioms TasakaFour.Column.half_zero
#print axioms TasakaFour.Column.thin_zero
#print axioms TasakaFour.Column.LastLayer.large_swap
#print axioms TasakaFour.Column.swap_test
#print axioms TasakaFour.Column.bounded_dim
#print axioms TasakaFour.Column.edge_cost
#print axioms TasakaFour.Column.low_part
#print axioms TasakaFour.Column.layer_dimension
#print axioms TasakaFour.Column.used_le
#print axioms TasakaFour.Column.layer_identity
#print axioms TasakaFour.Column.layer_iff
#print axioms TasakaFour.Column.lift_layer
#print axioms TasakaFour.Column.layer_test
#print axioms TasakaSpec.linear_iff_layer
#print axioms TasakaSpec.linear_iff_bracket
#print axioms TasakaFour.Column.Triple.Compatible.limits
#print axioms TasakaFour.Column.Triple.Compatible.boundary
#print axioms TasakaFour.Column.compatibleL
#print axioms TasakaFour.Column.compatibleR
#print axioms TasakaFour.Column.two_farL
#print axioms TasakaFour.Column.two_farR
#print axioms TasakaFour.Column.far_left
#print axioms TasakaFour.Column.far_right
#print axioms TasakaFour.Column.central_pair
#print axioms TasakaFour.Column.top_two
#print axioms TasakaFour.Column.Grid.row_zero
#print axioms TasakaFour.Column.Grid.row_relation
#print axioms TasakaFour.Column.Grid.detect
#print axioms TasakaFour.Column.Grid.coupled
#print axioms TasakaFour.Column.Grid.third_diagonal
#print axioms TasakaFour.Column.two_below
#print axioms TasakaFour.Column.Band.initial
#print axioms TasakaFour.Column.Band.shifted
#print axioms TasakaFour.Column.jump_interval
#print axioms TasakaFour.Column.Triple.Narrow.zero
#print axioms TasakaFour.Column.Triple.Closed.all
#print axioms TasakaFour.Column.Fringe.first
#print axioms TasakaFour.Column.Fringe.third_symm
#print axioms TasakaFour.Column.Fringe.second_two
#print axioms TasakaFour.Column.Fringe.last
#print axioms TasakaFour.Column.kill_second
#print axioms TasakaFour.Column.LastLayer.gap
#print axioms TasakaFour.Column.SumGrid.row_zero
#print axioms TasakaFour.Column.SumGrid.coupled
#print axioms TasakaFour.Column.third_positive
#print axioms TasakaFour.Column.top_three
#print axioms TasakaFour.Column.terminal_swap
#print axioms TasakaFour.Column.terminal_peel
#print axioms TasakaFour.Column.three_below_last
#print axioms TasakaFour.Column.bracket_move
#print axioms TasakaFour.Column.bracket_top
#print axioms TasakaFour.Column.third_from_brackets
#print axioms TasakaFour.Column.last_from_brackets
#print axioms TasakaFour.Column.LastLayer.bracket_ne
#print axioms TasakaFour.Column.LastLayer.detect
#print axioms TasakaFour.Column.lie_low_part
#print axioms TasakaFour.Column.lieLayerRank_eq
#print axioms TasakaFour.Column.lie_layer_iff
#print axioms TasakaFour.Column.PairTensor.equation
#print axioms TasakaFour.Column.PairTensor.extract_weave
#print axioms TasakaFour.Column.lie_zero_iff
#print axioms TasakaFour.Column.reflect_period
#print axioms TasakaFour.Column.doubleDiff_fixed
#print axioms TasakaFour.Column.flat_upper
#print axioms TasakaFour.Column.dynkin_eval
#print axioms TasakaFour.Column.flat_bijective
#print axioms TasakaFour.Column.bracket_balance
#print axioms TasakaFour.Column.iso_iff_bracketImage
#print axioms TasakaFour.Column.pair_dimensions
#print axioms TasakaFour.Column.panel_jump
#print axioms TasakaFour.Column.LastBracket.symmetric
#print axioms TasakaFour.Column.LastBracket.lt_of_far
#print axioms TasakaFour.Column.LastBracket.preceding
#print axioms TasakaFour.Column.LastBracket.far_bound
#print axioms TasakaFour.Column.bracket_obstruction
#print axioms TasakaFour.Column.LastLayer.sharp_gap
#print axioms TasakaFour.Column.Period.period
#print axioms TasakaFour.Column.Period.expand
#print axioms TasakaFour.Column.LastBracket.coefficient
#print axioms TasakaFour.Column.LastBracket.period
#print axioms TasakaFour.Column.LastBracket.nonzero_skew
#print axioms TasakaFour.Column.dynkin_pair
#print axioms TasakaFour.Column.brown_bracket_zero
#print axioms TasakaFour.Column.move_X
#print axioms TasakaFour.Column.move_Y
#print axioms TasakaFour.Column.move_Z
#print axioms TasakaFour.Column.small_brown
#print axioms TasakaFour.Column.small_rows
#print axioms TasakaFour.Column.small_outer
#print axioms TasakaFour.Column.Balanced.zero
#print axioms TasakaFour.Column.outer_symmetric
#print axioms TasakaFour.Column.outer_half
#print axioms TasakaFour.Column.half_balanced
#print axioms TasakaFour.Column.half_flat
#print axioms TasakaFour.Column.card_ordered
#print axioms TasakaFour.Column.order_sufficient
#print axioms TasakaFour.Column.tailOrder_sufficient
#print axioms TasakaFour.Column.last_initial
#print axioms TasakaFour.Column.TailOrder.first
#print axioms TasakaFour.Column.TailOrder.flat
#print axioms TasakaFour.Column.TailOrder.half
#print axioms TasakaFour.Column.SkipLast.moment
#print axioms TasakaFour.Column.SkipLast.next_low
#print axioms TasakaFour.Column.SkipLast.ordered_swap
#print axioms TasakaFour.Column.SkipLast.next_moment
#print axioms TasakaFour.Column.two_outer_zero
#print axioms TasakaFour.Column.two_lead
#print axioms TasakaFour.Column.two_reflection
#print axioms TasakaFour.Column.two_symmetric_zero
#print axioms TasakaFour.Column.Triple.Full.last
#print axioms TasakaFour.Column.Triple.Full.first
#print axioms TasakaFour.Column.maximal_last_zero
#print axioms TasakaFour.Column.maximal_first_zero
#print axioms TasakaFour.Column.LastLayer.side
#print axioms TasakaFour.Column.Peaks.tied
#print axioms TasakaFour.Column.Peaks.overlap
#print axioms TasakaFour.Mixed.factors
#print axioms TasakaFour.Mixed.positive
#print axioms TasakaFour.Mixed.vanish
#print axioms TasakaFour.Mixed.Skew.edge_zero
#print axioms TasakaFour.Mixed.Skew.zero
#print axioms TasakaFour.Mixed.both_inj
#print axioms TasakaFour.Mixed.lift_monomial
#print axioms TasakaFour.Mixed.detect
#print axioms TasakaFour.Mixed.row_pair
#print axioms TasakaFour.Mixed.extract
#print axioms TasakaFour.Mixed.model_tilt
#print axioms TasakaFour.Mixed.detect_column
#print axioms TasakaFour.Column.middle_from_last
#print axioms TasakaFour.Column.last_sym_zero
#print axioms TasakaFour.Column.last_difference
#print axioms TasakaFour.Column.FaceConditions.symmetric
#print axioms TasakaFour.Column.FaceConditions.front
#print axioms TasakaFour.Column.FaceConditions.back
#print axioms TasakaFour.Column.FaceConditions.overlap
#print axioms TasakaFour.Column.FaceConditions.corner
#print axioms TasakaFour.Column.FaceConditions.top_limit
#print axioms TasakaFour.Column.FaceConditions.period
#print axioms TasakaFour.Column.FaceConditions.slice_bound
#print axioms TasakaFour.Column.jump_gap
#print axioms TasakaFour.Column.FaceConditions.spread
#print axioms TasakaFour.Column.FaceConditions.bound
#print axioms TasakaFour.Packed.Block.checked
#print axioms TasakaFour.Packed.Block.certified
#print axioms TasakaFour.Packed.Trim.checked
#print axioms TasakaFour.Column.FaceConditions.rest_kernel
#print axioms TasakaFour.Column.FaceConditions.vanish_rest
#print axioms TasakaFour.Column.FaceConditions.vanish_last
#print axioms TasakaFour.Column.FaceConditions.first_skew
#print axioms TasakaFour.Column.FaceConditions.next_panel
#print axioms TasakaFour.Column.FaceConditions.of_low
#print axioms TasakaFour.Column.FaceConditions.growth
#print axioms TasakaFour.Column.LastLayer.witness
#print axioms TasakaFour.Column.LastLayer.obstruction
#print axioms TasakaFour.Column.FaceConditions.chain
#print axioms TasakaFour.Column.FaceConditions.sharp
#print axioms TasakaFour.Column.FaceConditions.leading_gap
#print axioms TasakaFour.Column.LastLayer.sharp
#print axioms TasakaFour.SliceForm.highest_estimate
#print axioms TasakaFour.SliceForm.highest_positive
#print axioms TasakaFour.SliceForm.highest_vanish
#print axioms TasakaFour.SliceForm.Match.vanish
#print axioms TasakaFour.SliceForm.joint_match
#print axioms TasakaFour.Column.FaceConditions.top_system
#print axioms TasakaFour.Column.FaceConditions.TopSystem.endpoint
#print axioms TasakaFour.Column.FaceConditions.ends
#print axioms TasakaFour.Column.LastLayer.ends
#print axioms TasakaFour.Column.end_fits
#print axioms TasakaFour.Column.LastLayer.end_detect
#print axioms TasakaFour.Column.end_iff
#print axioms TasakaFour.Column.end_lift
#print axioms TasakaFour.Column.end_failure
#print axioms TasakaFour.Column.max_swap_test
#print axioms TasakaSpec.linear_iff_recovery
#print axioms TasakaSpec.linear_iff_strict
#print axioms TasakaFour.Column.Recovery.rebuild_back
#print axioms TasakaFour.Column.Recovery.check_iff
#print axioms TasakaFour.Column.Recovery.toDiff_bijective
#print axioms TasakaFour.Column.Recovery.recovery_iff
#print axioms TasakaFour.Column.Recovery.comm_test
#print axioms TasakaFour.Column.Recovery.alt_sufficient
#print axioms TasakaFour.Column.Recovery.alt_failure
#print axioms TasakaFour.Column.Recovery.alt_witness
#print axioms TasakaFour.Column.Recovery.last_triangular
#print axioms TasakaFour.Column.Recovery.face_comm_zero
#print axioms TasakaFour.Column.Recovery.sorted_last
#print axioms TasakaFour.Column.Recovery.three_prices
#print axioms TasakaFour.Column.Recovery.no_strict
#print axioms TasakaFour.Column.Recovery.read_comm
#print axioms TasakaFour.Column.Recovery.strict_iff
#print axioms TasakaFour.Column.Recovery.strict_failure
#print axioms TasakaSpec.linear_iff_gap
#print axioms TasakaFour.Column.Recovery.TriJac.period
#print axioms TasakaFour.Column.Recovery.TriJac.quarter
#print axioms TasakaFour.Column.Recovery.small_price
#print axioms TasakaFour.Column.Recovery.short_tie
#print axioms TasakaFour.Column.Recovery.short_third
#print axioms TasakaFour.Column.Recovery.before_period
#print axioms TasakaFour.Column.Recovery.before_nonzero
#print axioms TasakaFour.Column.Recovery.gap_count
#print axioms TasakaFour.Column.Recovery.gap_le
#print axioms TasakaFour.Column.Recovery.view_injective
#print axioms TasakaFour.Column.Recovery.gap_iff
#print axioms TasakaFour.Column.Recovery.gap_failure
#print axioms TasakaSpec.linear_iff_record
#print axioms TasakaFour.Column.Recovery.rim_swap
#print axioms TasakaFour.Column.Recovery.corner_zero
#print axioms TasakaFour.Column.Recovery.core_mem
#print axioms TasakaFour.Column.Recovery.stamp_zero
#print axioms TasakaFour.Column.Recovery.packet_fits
#print axioms TasakaFour.Column.Recovery.record_dim
#print axioms TasakaFour.Column.Recovery.record_comm
#print axioms TasakaFour.Column.Recovery.record_tie
#print axioms TasakaFour.Column.Recovery.record_position
#print axioms TasakaFour.Column.Recovery.third_value
#print axioms TasakaFour.Column.Recovery.record_witness
#print axioms TasakaFour.Column.Recovery.RecordLimits.last_cases
#print axioms TasakaFour.Column.Recovery.record_failure
#print axioms TasakaFour.Column.Recovery.record_iff
#print axioms TasakaFour.Column.first_middle_zero
#print axioms TasakaFour.Column.FrontZero.two_eqn
#print axioms TasakaFour.Column.FrontZero.extract
#print axioms TasakaFour.Column.joint_iff_lie_zero
#print axioms TasakaFour.Column.joint_iff_weave
#print axioms TasakaSpec.linear_iff_rim
#print axioms TasakaFour.Column.Recovery.box_rim
#print axioms TasakaFour.Column.Recovery.Isolated.last_edge
#print axioms TasakaFour.Column.Recovery.Isolated.excluded
#print axioms TasakaFour.Column.Recovery.rim_fits
#print axioms TasakaFour.Column.Recovery.rim_identity
#print axioms TasakaFour.Column.Recovery.RimLimits.last_max
#print axioms TasakaFour.Column.Recovery.rim_failure
#print axioms TasakaFour.Column.Recovery.rim_iff
#print axioms TasakaSpec.linear_iff_corner
#print axioms TasakaFour.Column.Recovery.corner_balance
#print axioms TasakaFour.Column.Recovery.TiedTop.small
#print axioms TasakaFour.Column.Recovery.top_pair_iff
#print axioms TasakaFour.Column.Recovery.corner_fits
#print axioms TasakaFour.Column.Recovery.corner_detect
#print axioms TasakaFour.Column.Recovery.CornerLimits.last_skew
#print axioms TasakaFour.Column.Recovery.skew_injective
#print axioms TasakaFour.Column.Recovery.corner_failure
#print axioms TasakaFour.Column.Recovery.corner_iff
#print axioms TasakaFour.Column.Recovery.pure_iff
#print axioms TasakaFour.Column.Recovery.side_at
#print axioms TasakaFour.Column.Recovery.side_cap
#print axioms TasakaFour.Column.Recovery.corner_sym
#print axioms TasakaFour.Column.Recovery.side_from_comm
#print axioms TasakaFour.Column.Recovery.comm_cap
#print axioms TasakaFour.Column.Recovery.SidePeak.active
#print axioms TasakaFour.Column.Recovery.SidePeak.side_formula
#print axioms TasakaFour.Column.Recovery.SidePeak.bounds
#print axioms TasakaFour.Column.Recovery.SidePeak.first_gap
#print axioms TasakaFour.Column.Recovery.SidePeak.panel_iff
#print axioms TasakaFour.Column.Recovery.SidePeak.tight
#print axioms TasakaFour.Column.Recovery.SidePeak.row_nonsymm
#print axioms TasakaFour.Column.Recovery.SidePeak.narrow
#print axioms TasakaFour.Column.Recovery.CornerLimits.side_peak
#print axioms TasakaFour.Column.Recovery.CornerLimits.side_bounds
#print axioms TasakaFour.Column.Curvature.last_both
#print axioms TasakaFour.Column.Curvature.second_moment
#print axioms TasakaFour.Column.Curvature.cross_complete
#print axioms TasakaFour.Column.Curvature.bianchi_sorted
#print axioms TasakaFour.Column.Curvature.order_cross
#print axioms TasakaFour.Column.Curvature.conditions
#print axioms TasakaFour.Column.Curvature.sufficient
#print axioms TasakaFour.Column.Curvature.failure
#print axioms TasakaFour.Column.Curvature.period_formula
#print axioms TasakaFour.Column.Curvature.sorted_inj
#print axioms TasakaFour.Column.Curvature.flag_inj
#print axioms TasakaFour.Column.Curvature.grid_inj
#print axioms TasakaFour.Column.Curvature.free_grid
#print axioms TasakaFour.Column.Curvature.grid_fits
#print axioms TasakaFour.Column.Curvature.Written.pair
#print axioms TasakaFour.Column.Curvature.grid_sufficient
#print axioms TasakaFour.Column.Curvature.grid_failure
#print axioms TasakaFour.Column.Curvature.shear_detect
#print axioms TasakaFour.Column.Curvature.first_eq
#print axioms TasakaFour.Column.Curvature.output_eq
#print axioms TasakaFour.Column.Curvature.binary_iff
#print axioms TasakaFour.Column.Curvature.output_initial
#print axioms TasakaFour.Column.Curvature.Witness.active
#print axioms TasakaFour.Column.Curvature.two_wedge
#print axioms TasakaFour.Column.Curvature.mix_eq
#print axioms TasakaFour.Column.Curvature.input_eq
#print axioms TasakaFour.Column.Curvature.closed_eq
#print axioms TasakaFour.Column.Curvature.system_failure
#print axioms TasakaFour.Column.Curvature.head
#print axioms TasakaFour.Column.Curvature.Head.split
#print axioms TasakaFour.Column.Curvature.Head.zero
#print axioms TasakaFour.Column.Curvature.extend_split
#print axioms TasakaFour.Column.Curvature.extend_one
#print axioms TasakaFour.Column.Curvature.Split.rest_support
#print axioms TasakaFour.Column.Curvature.face_zero_iff
#print axioms TasakaFour.Column.Curvature.middle_sum
#print axioms TasakaFour.Column.Curvature.head_sum
#print axioms TasakaFour.Column.Curvature.binary_iff_tri
#print axioms TasakaFour.Column.Curvature.gradient_tri
#print axioms TasakaFour.Column.Curvature.interior_tri
#print axioms TasakaFour.Column.Curvature.interior_axes
#print axioms TasakaFour.Column.Curvature.PrefixSym.tri
#print axioms TasakaFour.Column.Curvature.PrefixSym.top
#print axioms TasakaFour.Column.Curvature.PrefixSym.next
#print axioms TasakaFour.Column.Curvature.PrefixSym.peaks
#print axioms TasakaFour.Column.Curvature.PrefixSym.scale
#print axioms TasakaFour.Column.Curvature.PrefixSym.visible
#print axioms TasakaFour.Column.Curvature.PrefixSym.region
#print axioms TasakaFour.Column.Curvature.BinaryLeft.tensor
#print axioms TasakaFour.Column.Curvature.BinaryLeft.symmetric
#print axioms TasakaFour.Column.Curvature.BinaryLeft.eqn
#print axioms TasakaFour.Column.Curvature.BinaryLeft.keep
#print axioms TasakaFour.Column.Curvature.BinaryLeft.unique
#print axioms TasakaFour.Column.Curvature.FloorAt.third
#print axioms TasakaFour.Column.Curvature.FloorAt.last
#print axioms TasakaFour.Column.Curvature.FloorAt.reflect
#print axioms TasakaFour.Column.Curvature.FloorAt.lead
#print axioms TasakaFour.Column.Curvature.FloorAt.ascend_eq
#print axioms TasakaFour.Column.Curvature.FloorAt.test
#print axioms TasakaFour.Column.Curvature.prefix_induction
#print axioms TasakaFour.Column.Curvature.binary_sufficient
#print axioms TasakaFour.Column.Series.split_weight
#print axioms TasakaFour.Column.Series.first_period
#print axioms TasakaFour.Column.Series.period_rise
#print axioms TasakaFour.Column.Series.rise_mark
#print axioms TasakaFour.Column.Series.Chain.head_trace
#print axioms TasakaFour.Column.Series.Chain.shorten
#print axioms TasakaFour.Column.Series.lower_scaled
#print axioms TasakaFour.Column.Series.diag_chain
#print axioms TasakaFour.Column.Series.weight_unique
#print axioms TasakaFour.Column.Series.extract_periods
#print axioms TasakaFour.Column.Series.interior_axis
#print axioms TasakaFour.Column.Series.extra_chain
#print axioms TasakaFour.Column.Series.twice_source
#print axioms TasakaFour.Column.Series.source_skew
#print axioms TasakaFour.Column.Series.diag_twice
#print axioms TasakaFour.Column.Series.diag_sample
#print axioms TasakaFour.Column.Series.window_symm
#print axioms TasakaFour.Column.Series.row_symm
#print axioms TasakaFour.Column.Series.interior_table
#print axioms TasakaFour.Column.Series.gradient_of_table
#print axioms TasakaFour.Column.Curvature.SymMom.step
#print axioms TasakaFour.Column.Curvature.SymMom.classify
#print axioms TasakaFour.Column.Curvature.PrefixSym.final_sym
#print axioms TasakaFour.Column.Curvature.PrefixSym.constant_face
#print axioms TasakaFour.Column.Curvature.PrefixSym.high_last
#print axioms TasakaFour.Column.Curvature.pattern_eqn
#print axioms TasakaFour.Column.Curvature.Initial.swap
#print axioms TasakaFour.Column.Curvature.Initial.formula
#print axioms TasakaFour.Column.Curvature.Initial.boundary
#print axioms TasakaFour.Column.Curvature.PrefixSym.model
#print axioms TasakaFour.Column.Curvature.PrefixSym.model_edge
#print axioms TasakaFour.Column.Curvature.Initial.axis_zero
#print axioms TasakaFour.Column.Curvature.PrefixSym.axis_bound
#print axioms TasakaFour.Column.Curvature.PrefixSym.final_bound
#print axioms TasakaFour.Column.Curvature.PrefixSym.dichotomy
#print axioms TasakaFour.Column.Curvature.FrontBound.value
#print axioms TasakaFour.Column.Curvature.FrontBound.constant
#print axioms TasakaFour.Column.Curvature.Witness.no_separation
#print axioms TasakaFour.Column.Curvature.near_failure
#print axioms TasakaFour.Column.Curvature.HighThird.tri
#print axioms TasakaFour.Column.Curvature.HighThird.upper
#print axioms TasakaFour.Column.Curvature.HighThird.middle
#print axioms TasakaFour.Column.Curvature.HighThird.link
#print axioms TasakaFour.Column.Curvature.HighThird.before_scaled
#print axioms TasakaFour.Column.Curvature.HighThird.quarter
#print axioms TasakaFour.Column.Curvature.HighThird.highest
#print axioms TasakaFour.Column.Curvature.HighThird.excluded
#print axioms TasakaFour.Column.Curvature.third_near
#print axioms TasakaFour.Column.Curvature.tests_dim
#print axioms TasakaFour.Column.Curvature.observe_zero
#print axioms TasakaFour.Column.Curvature.observeTop_zero
#print axioms TasakaFour.Column.Curvature.third_price
#print axioms TasakaFour.Column.Curvature.upper_price
#print axioms TasakaFour.Column.Curvature.grid_lower
#print axioms TasakaFour.Column.Curvature.tests_fit_large
#print axioms TasakaFour.Column.Curvature.tests_fit
#print axioms TasakaFour.Column.Curvature.tests_pack
#print axioms TasakaFour.Column.Curvature.third_failure
#print axioms TasakaFour.Column.Curvature.HighThird.top_middle
#print axioms TasakaFour.Column.Curvature.HighThird.side_short
#print axioms TasakaFour.Column.Curvature.HighThird.upper_short
#print axioms TasakaFour.Column.Curvature.HighThird.middle_short
#print axioms TasakaFour.Column.Curvature.sharp_third
#print axioms TasakaFour.Column.Curvature.ThirdWitness.last_short
#print axioms TasakaFour.Column.Curvature.ThirdWitness.no_tie
#print axioms TasakaFour.Column.Curvature.tail_moments
#print axioms TasakaFour.Column.Curvature.ThirdWitness.near_front
#print axioms TasakaFour.Column.Curvature.ThirdWitness.penultimate
#print axioms TasakaFour.Column.Curvature.ThirdWitness.far_faces
#print axioms TasakaFour.Column.Curvature.ThirdWitness.far_size
#print axioms TasakaFour.Column.Curvature.restore
#print axioms TasakaFour.Column.Curvature.Potential.jac
#print axioms TasakaFour.Column.Curvature.Potential.three_end
#print axioms TasakaFour.Column.Curvature.Potential.three_sum
#print axioms TasakaFour.Column.Curvature.Potential.nested_value
#print axioms TasakaFour.Column.Curvature.Potential.closed_iff
#print axioms TasakaFour.Column.Curvature.word_failure
#print axioms TasakaFour.Column.Curvature.word_sufficient
#print axioms TasakaFour.Column.Curvature.adjust_comm
#print axioms TasakaFour.Column.Curvature.shear_diff
#print axioms TasakaFour.Column.Curvature.tri_curve
#print axioms TasakaFour.Column.Curvature.split_iff_curve
#print axioms TasakaFour.Column.Curvature.spin_side
#print axioms TasakaFour.Column.Series.curve_coeff
#print axioms TasakaFour.Column.Series.power_diag
#print axioms TasakaFour.Column.Series.divide_add
#print axioms TasakaFour.Column.Series.curve_plane
#print axioms TasakaFour.Column.Series.Lift.unique
#print axioms TasakaFour.Column.Series.curvature_lift
#print axioms TasakaFour.Column.Series.wedge_lift
#print axioms TasakaFour.Column.Series.spread_lift
#print axioms TasakaFour.Column.Series.system_plane
#print axioms TasakaFour.Column.Series.curve_plane_iff
#print axioms TasakaFour.Column.Series.closed_iff_plane
#print axioms TasakaFour.Column.Curvature.head_shear
#print axioms TasakaFour.Column.Curvature.boundary_curve
#print axioms TasakaFour.Column.Series.boundary_plane
#print axioms TasakaFour.Column.Curvature.two_weighted
#print axioms TasakaFour.Column.Curvature.Split.edge
#print axioms TasakaFour.Column.Curvature.Head.first_bound
#print axioms TasakaFour.Column.Curvature.Head.shear_eq
#print axioms TasakaFour.Column.Curvature.Head.node
#print axioms TasakaFour.Column.Curvature.Head.of_marked_zero
#print axioms TasakaFour.Column.Jet.ray_turn
#print axioms TasakaFour.Column.Jet.ray_formula
#print axioms TasakaFour.Column.Jet.separate
#print axioms TasakaFour.Column.Jet.Mode.recurrence
#print axioms TasakaFour.Column.Jet.Pure.rec
#print axioms TasakaFour.Column.Jet.read_zero
#print axioms TasakaFour.Column.Jet.read_even
#print axioms TasakaFour.Column.Jet.orbit_zero
#print axioms TasakaFour.Column.Jet.pure_of_even
#print axioms TasakaFour.Column.Jet.diff_succ
#print axioms TasakaFour.Column.Jet.diff_even
#print axioms TasakaFour.Column.Jet.Compatible.pure
#print axioms TasakaFour.Column.Jet.Compatible.recurrence
#print axioms TasakaFour.Column.Jet.Compatible.reflect
#print axioms TasakaFour.Column.Jet.extra_eq
#print axioms TasakaFour.Column.Jet.Reflection.formula
#print axioms TasakaFour.Column.Jet.Reflection.center
#print axioms TasakaFour.Column.Jet.Compatible.initial
#print axioms TasakaFour.Column.Jet.Initial.clear
#print axioms TasakaFour.Column.Jet.product_valuation
#print axioms TasakaFour.Column.Jet.Reflection.cancel
#print axioms TasakaFour.Column.Jet.Compatible.unscaled
#print axioms TasakaFour.Column.Jet.Compatible.constant
#print axioms TasakaFour.Column.Jet.Difference.compatible
#print axioms TasakaFour.Column.Jet.Difference.zero
#print axioms TasakaFour.Column.Curvature.Node.hollow
#print axioms TasakaFour.Column.Curvature.Node.axis_or_interior
#print axioms TasakaFour.Column.Curvature.strict_head
#print axioms TasakaFour.Column.Curvature.strict_bound
#print axioms TasakaFour.Column.Curvature.strict_alternatives
#print axioms TasakaFour.Column.Curvature.marked_shear
#print axioms TasakaFour.Column.Curvature.face_node_iff
#print axioms TasakaFour.Column.Curvature.face_alternatives
#print axioms TasakaFour.Column.Curvature.transit_eq
#print axioms TasakaFour.Column.Curvature.third_eq
#print axioms TasakaFour.Column.Curvature.fourth_eq
#print axioms TasakaFour.Column.Curvature.observeFace_zero
#print axioms TasakaFour.Column.Curvature.face_short
#print axioms TasakaFour.Column.Curvature.read_binary
#print axioms TasakaFour.Column.Curvature.top_triple
#print axioms TasakaFour.Column.Curvature.simple_of_zero
#print axioms TasakaFour.Column.Curvature.simple_of_binary
#print axioms TasakaFour.Column.Curvature.two_family
#print axioms TasakaFour.Column.Curvature.SimpleFace.without_third
#print axioms TasakaFour.Column.Curvature.SimpleFace.stopped
#print axioms TasakaFour.Column.Curvature.HighThird.excluded_of_link
#print axioms TasakaFour.Column.Curvature.HighThird.link_face
#print axioms TasakaFour.Column.Curvature.MarkRead.near
#print axioms TasakaFour.Column.Curvature.binary_iff_balanced
#print axioms TasakaFour.Column.Curvature.MarkRead.last_simple
#print axioms TasakaFour.Column.Curvature.MarkRead.tied
#print axioms TasakaFour.Column.Curvature.marked_fit
#print axioms TasakaFour.Column.Curvature.mark_pack
#print axioms TasakaFour.Column.Curvature.mark_failure
#print axioms TasakaFour.Column.Curvature.MarkWitness.strict
#print axioms TasakaFour.Column.Curvature.all_shear
#print axioms TasakaFour.Column.Curvature.sideSkew_value
#print axioms TasakaFour.Column.Curvature.balanced_iff_tri
#print axioms TasakaFour.Column.Curvature.all_curve
#print axioms TasakaFour.Column.Curvature.bend_sym
#print axioms TasakaFour.Column.Curvature.TailBound.period
#print axioms TasakaFour.Column.Curvature.TailBound.leading
#print axioms TasakaFour.Column.Curvature.TailBound.difference
#print axioms TasakaFour.Pascal.reflect_zero
#print axioms TasakaFour.Pascal.cube_zero
#print axioms TasakaFour.Column.Curvature.small_potential
#print axioms TasakaFour.Column.Curvature.small_two
#print axioms TasakaFour.Column.Curvature.Small.evaluate
#print axioms TasakaFour.Column.Curvature.Small.reflect
#print axioms TasakaFour.Column.Curvature.Small.vanish
#print axioms TasakaFour.Column.Curvature.last_letter
#print axioms TasakaFour.Column.Curvature.System.high
#print axioms TasakaFour.Column.Curvature.MarkWitness.high
#print axioms TasakaFour.Lacuna.three_powers
#print axioms TasakaFour.Lacuna.simple_zero
#print axioms TasakaFour.Column.Series.wedge_gap
#print axioms TasakaFour.Column.Curvature.LowThird.period
#print axioms TasakaFour.Column.Curvature.Small.period
#print axioms TasakaFour.Column.Curvature.Small.sparse_output
#print axioms TasakaFour.Column.Curvature.Small.early
#print axioms TasakaFour.Pascal.window
#print axioms TasakaFour.Column.Curvature.Small.subblock
#print axioms TasakaFour.Column.Curvature.Small.separated
#print axioms TasakaFour.Column.Curvature.EndPeak.sum_bound
#print axioms TasakaFour.Column.Curvature.EndPeak.grid_bound
#print axioms TasakaFour.Column.Curvature.System.grid_high
#print axioms TasakaFour.Column.Curvature.Jacobi.reconstruct_comm
#print axioms TasakaFour.Column.Curvature.Jacobi.reconstruct_full
#print axioms TasakaFour.Column.Curvature.comm_shear
#print axioms TasakaFour.Column.Curvature.comm_inverse
#print axioms TasakaFour.Column.Curvature.three_iff
#print axioms TasakaFour.Column.Curvature.stage_error
#print axioms TasakaFour.Column.Curvature.LowThird.stage_law
#print axioms TasakaFour.Column.Curvature.EndPeak.column
#print axioms TasakaFour.Column.Curvature.Above.error
#print axioms TasakaFour.Column.Curvature.stage_wt
#print axioms TasakaFour.Column.Curvature.System.step
#print axioms TasakaFour.Column.Curvature.SplitTable.pas_undo
#print axioms TasakaFour.Column.Curvature.SplitTable.twoRows_sym
#print axioms TasakaFour.Column.Curvature.SplitTable.symmetric
#print axioms TasakaFour.Column.Curvature.SplitTable.balance
#print axioms TasakaFour.Column.Curvature.SplitTable.extension
#print axioms TasakaFour.Column.Curvature.SplitTable.Balanced.from_split
#print axioms TasakaFour.Column.Curvature.SplitTable.of_core
#print axioms TasakaFour.Column.Curvature.SplitTable.rigid_small
#print axioms TasakaFour.Column.Curvature.separate_periods
#print axioms TasakaFour.Column.Curvature.tri_period_zero
#print axioms TasakaFour.Column.Curvature.Hollow.tri_of_rigid
#print axioms TasakaFour.Column.Curvature.Node.point_detect
#print axioms TasakaFour.Column.Curvature.gaps
#print axioms TasakaFour.Column.Curvature.Split.before
#print axioms TasakaFour.Column.Curvature.Split.gaps_bound
#print axioms TasakaFour.Column.Curvature.Split.size
#print axioms TasakaFour.Column.Curvature.Split.box_size
#print axioms TasakaFour.Column.Curvature.strict_size
#print axioms TasakaFour.Column.Curvature.Split.short_zero
#print axioms TasakaFour.Column.Curvature.head_dim
#print axioms TasakaFour.Column.Curvature.strict_detect
#print axioms TasakaFour.Column.Curvature.tail_dim
#print axioms TasakaFour.Column.Curvature.local_face
#print axioms TasakaFour.Column.Curvature.local_upper
#print axioms TasakaFour.Column.Curvature.joint_dim
#print axioms TasakaFour.Column.Curvature.joint_failure_of_price
#print axioms TasakaFour.Column.Curvature.JointRead.last
#print axioms TasakaFour.Column.Curvature.JointRead.marked
#print axioms TasakaFour.Column.Curvature.JointRead.upper
#print axioms TasakaFour.Column.Curvature.JointCost.lower
#print axioms TasakaFour.Column.Curvature.JointCost.head_full
#print axioms TasakaFour.Column.Curvature.JointCost.head_short
#print axioms TasakaFour.Column.Curvature.JointCost.row_diff
#print axioms TasakaFour.Column.Curvature.JointCost.bill_short
#print axioms TasakaFour.Column.Curvature.JointCost.initial
#print axioms TasakaFour.Column.Curvature.JointCost.upper
#print axioms TasakaFour.Column.Curvature.joint_fit
#print axioms TasakaFour.Column.Curvature.joint_failure
#print axioms TasakaFour.Column.Curvature.JointRead.last_simple
#print axioms TasakaFour.Column.Curvature.JointRead.tied
#print axioms TasakaFour.Column.Curvature.joint_near
#print axioms TasakaFour.Column.Curvature.JointCost.initial_extra
#print axioms TasakaFour.Column.Curvature.Head.second
#print axioms TasakaFour.Column.Curvature.above_second
#print axioms TasakaFour.Column.Curvature.raised_axis
#print axioms TasakaFour.Column.Curvature.raised_local
#print axioms TasakaFour.Column.Curvature.joint_reserve
#print axioms TasakaFour.Column.Curvature.two_share
#print axioms TasakaFour.Column.Curvature.separate_failure
#print axioms TasakaFour.Column.Curvature.SeparateRead.last
#print axioms TasakaFour.Column.Curvature.SeparateRead.axis
#print axioms TasakaFour.Column.Curvature.SeparateRead.penultimate
#print axioms TasakaFour.Column.Curvature.SeparateRead.limits
#print axioms TasakaFour.Column.Curvature.SeparateRead.top_symmetric
#print axioms TasakaFour.Column.Curvature.SeparateRead.far_faces
#print axioms TasakaFour.Column.Curvature.SeparateRead.terminal_gap
#print axioms TasakaFour.Column.Square.tensor_wt
#print axioms TasakaFour.Column.Square.bianchi
#print axioms TasakaFour.Column.Square.mix_zero
#print axioms TasakaFour.Column.Square.trace_zero
#print axioms TasakaFour.Column.Square.trace_axis
#print axioms TasakaFour.Column.Square.mix_inside
#print axioms TasakaFour.Column.Square.trace_inside
#print axioms TasakaFour.Column.Square.mono_add
#print axioms TasakaFour.Column.Square.mono_coeff
#print axioms TasakaFour.Column.Square.pile_cut
#print axioms TasakaFour.Column.Square.trace_small
#print axioms TasakaFour.Column.Square.trace_plane
#print axioms TasakaFour.Column.Square.band_shift
#print axioms TasakaFour.Column.Square.four_shift
#print axioms TasakaFour.Column.Square.mix_plane
#print axioms TasakaFour.Column.Square.four_h
#print axioms TasakaFour.Column.Square.four_law
#print axioms TasakaFour.Column.Square.law.recover
#print axioms TasakaFour.Column.Square.frame_quad
#print axioms TasakaFour.Column.Square.frame_both
#print axioms TasakaFour.Column.Square.frame_closed
#print axioms TasakaFour.Column.Square.frame_split
#print axioms TasakaFour.Column.Square.on_plane
#print axioms TasakaFour.Column.Square.plane_diag
#print axioms TasakaFour.Column.Square.plane_axis
#print axioms TasakaFour.Column.Square.symmetric_plane
#print axioms TasakaFour.Column.Square.plane_unique
#print axioms TasakaFour.Column.Square.determine_axis
#print axioms TasakaFour.Column.Square.split_square
#print axioms TasakaFour.Column.Square.split_vand
#print axioms TasakaFour.Column.Square.square_factor
#print axioms TasakaFour.Column.Square.slopes
#print axioms TasakaFour.Column.Square.tangent_const
#print axioms TasakaFour.Column.Square.branch_slope
#print axioms TasakaFour.Column.Square.branch_test
#print axioms TasakaFour.Column.Square.strip_double
#print axioms TasakaFour.Column.Square.plane_order
#print axioms TasakaFour.Column.Square.extract
#print axioms TasakaFour.Column.Square.low_lead
#print axioms TasakaFour.Column.Square.bottom_formula
#print axioms TasakaFour.Column.Square.excessive_order
#print axioms TasakaFour.Column.Curvature.HighThird.transport_sym
#print axioms TasakaFour.Column.Curvature.HighThird.corrected_eq
#print axioms TasakaFour.Column.Curvature.HighThird.corrected_binary
#print axioms TasakaFour.Column.Curvature.StartsBelow.side
#print axioms TasakaFour.Column.Curvature.StartsBelow.tri
#print axioms TasakaFour.Column.Curvature.HighThird.corrected_tri
#print axioms TasakaFour.Column.Curvature.run_insert
#print axioms TasakaFour.Column.Curvature.first_at_gap
#print axioms TasakaFour.Column.Curvature.carried_value
#print axioms TasakaFour.Column.Curvature.HighThird.remaining
#print axioms TasakaFour.Column.Curvature.HighThird.first_decomposition
#print axioms TasakaFour.Column.Curvature.topRows_zero
#print axioms TasakaFour.Column.Curvature.bounded_price
#print axioms TasakaFour.Column.Curvature.lowProject_zero
#print axioms TasakaFour.Column.Curvature.end_bands_failure
#print axioms TasakaFour.Column.Curvature.BothFit.long
#print axioms TasakaFour.Column.Curvature.radius_fit
#print axioms TasakaFour.Column.Curvature.radius_lower
#print axioms TasakaFour.Column.Curvature.radius_failure
#print axioms TasakaFour.Column.Pentagon.Along.fixed
#print axioms TasakaFour.Column.Pentagon.Invisible.flat
#print axioms TasakaFour.Column.Pentagon.Edge.of_flat
#print axioms TasakaFour.Column.Pentagon.Edge.recover
#print axioms TasakaFour.Column.Pentagon.four_detect
#print axioms TasakaFour.Column.Pentagon.Masked.zero
#print axioms TasakaFour.Column.Pentagon.visible_failure
#print axioms TasakaFour.Column.Pentagon.opening
#print axioms TasakaFour.Column.Pentagon.early
#print axioms TasakaFour.Column.Pentagon.diff
#print axioms TasakaFour.Column.Pentagon.shift_formula
#print axioms TasakaFour.Column.Pentagon.eval_shift
#print axioms TasakaFour.Column.Pentagon.joint_diff
#print axioms TasakaFour.Column.Pentagon.planes
#print axioms TasakaFour.Column.Pentagon.planeSum.exchange
#print axioms TasakaFour.Column.Pentagon.decomposition
#print axioms TasakaFour.Column.Pentagon.joint_boundary
#print axioms TasakaFour.Column.Pentagon.joint_corner
#print axioms TasakaFour.Column.Pentagon.shift_slope
#print axioms TasakaFour.Column.Pentagon.crease
#print axioms TasakaFour.Column.Pentagon.Blank.transverse
#print axioms TasakaFour.Column.two_annihilates
#print axioms TasakaFour.Column.two_disjoint
#print axioms TasakaFour.Column.Triple.NoAlt.first_empty
#print axioms TasakaFour.Column.Triple.NoAlt.middle_two
#print axioms TasakaFour.Column.Triple.NoAlt.limits
#print axioms TasakaFour.Column.Recovery.LocalPeaks.near
#print axioms TasakaFour.Column.Curvature.Hollow.low_moments
#print axioms TasakaFour.Column.Curvature.Hollow.upper_width
#print axioms TasakaFour.Column.Curvature.Hollow.five
#print axioms TasakaFour.Column.Curvature.peak_period
#print axioms TasakaFour.Column.Curvature.peak_distinct
#print axioms TasakaFour.Column.Curvature.Hollow.crosses
#print axioms TasakaFour.Column.Curvature.Hollow.sixfold
#print axioms TasakaFour.Column.Curvature.Node.sharp
#print axioms TasakaFour.Column.Curvature.drop_axes_wedge
#print axioms TasakaFour.Column.Curvature.Hollow.last_bound
#print axioms TasakaFour.Column.Curvature.Hollow.extreme
#print axioms TasakaFour.Column.Curvature.Node.last_change
#print axioms TasakaFour.EvenRows.three_row
#print axioms TasakaFour.EvenRows.step_mono
#print axioms TasakaFour.EvenRows.step_row
#print axioms TasakaFour.EvenRows.form_step
#print axioms TasakaFour.EvenRows.recover_triple
#print axioms TasakaFour.EvenRows.extend_four
#print axioms TasakaFour.EvenRows.mean_original
#print axioms TasakaFour.EvenRows.extend_inj
#print axioms TasakaFour.EvenRows.last_zero
#print axioms TasakaFour.EvenRows.brown_extension
#print axioms TasakaFour.EvenRows.boundary
#print axioms TasakaFour.EvenRows.positive
#print axioms TasakaFour.EvenRows.mean_iff
#print axioms TasakaFour.EvenRows.iso_iff_sign
#print axioms TasakaFour.EvenRows.global_iff_sign
#print axioms TasakaFour.EvenRows.Graph.face_triangle
#print axioms TasakaFour.EvenRows.Graph.face_cycle
#print axioms TasakaFour.EvenRows.Graph.face_rev
#print axioms TasakaFour.EvenRows.Graph.face_sum
#print axioms TasakaFour.EvenRows.Graph.right_insert
#print axioms TasakaFour.EvenRows.Graph.perimeter
#print axioms TasakaFour.EvenRows.Graph.cycle
#print axioms TasakaFour.EvenRows.Graph.dynkin_eval
#print axioms TasakaFour.EvenRows.Graph.whole_cycle
#print axioms TasakaFour.EvenRows.Graph.whole_original
#print axioms TasakaFour.EvenRows.Graph.whole_average
#print axioms TasakaFour.EvenRows.Graph.faces_iff
#print axioms TasakaFour.EvenRows.Graph.whole_eq
#print axioms TasakaFour.EvenRows.Graph.graph_iff
#print axioms TasakaFour.EvenRows.Graph.edge_laws
#print axioms TasakaFour.EvenRows.Graph.walk_edge
#print axioms TasakaFour.EvenRows.Graph.Laws.extract
#print axioms TasakaFour.EvenRows.Graph.Laws.invert
#print axioms TasakaFour.EvenRows.Graph.symmetric_iff
#print axioms TasakaFour.EvenRows.Graph.double_perimeter
#print axioms TasakaFour.EvenRows.Graph.triangle_repeated
#print axioms TasakaFour.EvenRows.Graph.double_primitive
#print axioms TasakaFour.EvenRows.Graph.double_whole
#print axioms TasakaFour.EvenRows.Graph.double_iff
#print axioms TasakaFour.EvenRows.Graph.section_repeat
#print axioms TasakaFour.EvenRows.Graph.double_repeat
#print axioms TasakaFour.EvenRows.Graph.double_same
#print axioms TasakaFour.EvenRows.Graph.loop_area
#print axioms TasakaFour.EvenRows.Graph.eliminate
#print axioms TasakaFour.EvenRows.Graph.read_zero
#print axioms TasakaFour.EvenRows.Graph.read_repeated
#print axioms TasakaFour.EvenRows.Graph.tri_mean
#print axioms TasakaFour.EvenRows.Graph.tri_reflect
#print axioms TasakaFour.EvenRows.Graph.remove_average
#print axioms TasakaFour.EvenRows.Graph.tri_polynomial
#print axioms TasakaFour.EvenRows.Graph.joint_poly
#print axioms TasakaFour.EvenRows.Graph.joint_restore
#print axioms TasakaFour.EvenRows.Graph.shared
#print axioms TasakaFour.EvenRows.Graph.area_translate
#print axioms TasakaFour.EvenRows.Graph.equal_edge
#print axioms TasakaFour.EvenRows.Graph.repeat_adjacent
#print axioms TasakaFour.EvenRows.Graph.repeat_other
#print axioms TasakaFour.EvenRows.Graph.double_boundary
#print axioms TasakaFour.EvenRows.Graph.face_twice
#print axioms TasakaFour.EvenRows.Graph.nest_thrice
#print axioms TasakaFour.EvenRows.Graph.whole_thrice
#print axioms TasakaFour.EvenRows.Graph.triple_odd
#print axioms TasakaFour.EvenRows.Graph.triple_skew
#print axioms TasakaFour.EvenRows.Graph.triple_progression
#print axioms TasakaFour.EvenRows.Graph.triple_special
#print axioms TasakaFour.Column.Curvature.Potential.end_zero
#print axioms TasakaFour.Column.Curvature.Potential.zero_moment
#print axioms TasakaFour.Column.Curvature.Potential.closed_initial
#print axioms TasakaFour.Column.Curvature.intoTest_bijective
#print axioms TasakaFour.Column.Curvature.lift_column
#print axioms TasakaFour.Column.Curvature.Potential.act_brown
#print axioms TasakaFour.Column.Curvature.Potential.act_bracket
#print axioms TasakaFour.Column.Curvature.Potential.nil_brown
#print axioms TasakaFour.Column.Curvature.Potential.realize
#print axioms TasakaFour.Column.Curvature.closed_realized
#print axioms TasakaFour.Column.Curvature.canonical
#print axioms TasakaFour.Column.Curvature.closed_unique
#print axioms TasakaFour.Column.Curvature.System.realize
#print axioms TasakaFour.Column.Curvature.WordSystem.system
#print axioms TasakaFour.Column.Curvature.closed_inj
#print axioms TasakaFour.Column.Curvature.closed_dim
#print axioms TasakaFour.Column.Curvature.closed_mem
#print axioms TasakaFour.Column.Curvature.meter_parts
#print axioms TasakaFour.Column.Curvature.closed_balance
#print axioms TasakaFour.Column.Curvature.closed_lower
#print axioms TasakaFour.Column.Curvature.closed_sufficient
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.slope_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Regular.divide
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Regular.read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.rectangle
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.first_factor
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.scale_test
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.lowest_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.panel_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.drift_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Order.factor
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Correspondence.oddLayer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.OddLayer.forward_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Correspondence.odd_order
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.parallel_laws
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.order_parallel
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shrink_signs
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.edge_order
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.edge_factor
#print axioms TasakaFour.Column.Curvature.back_bracket_zero
#print axioms TasakaFour.Column.Curvature.closed_intersection
#print axioms TasakaFour.Column.Curvature.cross_balance
#print axioms TasakaFour.Column.Curvature.closed_sum
#print axioms TasakaFour.Column.Curvature.cross_upper
#print axioms TasakaFour.Column.Curvature.closed_defect
#print axioms TasakaFour.Column.Curvature.iso_iff_closed
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Regular.choose_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.reflected_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.TopAt.odd
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.TopAt.next
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.thin_top_flip
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.crown_equal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.raw_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.hybrid_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.lead_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.crown_leader
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.leader_failure
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.double_of_leader
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.DivBy.addT
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Frame.triangle_div
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Frame.factor
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_frame
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_paired
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Leader.ridge_even
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.leader_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_balance
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_obstruction
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.frame_dress
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.leader_quotient
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.ridge
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.zoomed
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.sample_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.contract
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.no_peak
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.disk
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.radial
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.oscillation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.double_oscillation
#print axioms TasakaFour.EvenRows.Graph.double_split
#print axioms TasakaFour.EvenRows.Graph.both_double
#print axioms TasakaFour.EvenRows.Graph.double_joint_iff
#print axioms TasakaFour.EvenRows.Graph.double_mem
#print axioms TasakaFour.EvenRows.Graph.double_failure
#print axioms TasakaFour.EvenRows.Graph.tail_iff_double
#print axioms TasakaFour.EvenRows.Graph.matched_of_period
#print axioms TasakaFour.EvenRows.Graph.matched_split
#print axioms TasakaFour.EvenRows.Graph.iso_split
#print axioms TasakaFour.EvenRows.Graph.iso_failure
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.test_sum
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.cast_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.eliminate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.check_sound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D5.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.series_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D0.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D1.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D2.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D3.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D4.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.dropT
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.dropV
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Grade.divide
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Grade.generated
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.part_residue
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.some_part
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Covers.span
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Certified.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Certified.kill_series
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.certified_small
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.angular_series
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.parts_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.no_low_factor
#print axioms TasakaFour.EvenRows.Graph.noResidue_small
#print axioms TasakaFour.EvenRows.Graph.high_of_directional
#print axioms TasakaFour.EvenRows.Graph.double_of_high
#print axioms TasakaFour.EvenRows.Graph.iso_high
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.rate_small
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.sphere_contraction
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Fixed.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D6.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D7.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D8.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D9.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D10.kill
#print axioms TasakaFour.EvenRows.Graph.noResidue_ten
#print axioms TasakaFour.EvenRows.Graph.parts_through_twenty
#print axioms TasakaFour.EvenRows.Graph.double_of_eleven
#print axioms TasakaFour.EvenRows.Graph.rate_tenth
#print axioms TasakaFour.EvenRows.Graph.excursion_of_high
#print axioms TasakaFour.EvenRows.Graph.sphere_of_high
#print axioms TasakaFour.EvenRows.Graph.iso_sphere
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.degree
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.ridge
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.rays
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.paired
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.nonzero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.misses
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Example.excluded
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D11.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Joint.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D12.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D13.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D14.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D15.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D16.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D17.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D18.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Joint.join
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Joint.bands
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D19.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D20.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sample231
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sample132
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sample124
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.reverse
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.third
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.fourth
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.difference
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.eight_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.transport
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.along
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.shrink
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.cube_max
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.ladder
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.progress
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.excluded
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.sector
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.simultaneous
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.ridge_move
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.arc
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.joint
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.weighted_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sign_change
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.cone_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.restrict_all
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.six_points
#print axioms TasakaFour.EvenRows.Graph.noResidue_twenty
#print axioms TasakaFour.EvenRows.Graph.parts_through_forty
#print axioms TasakaFour.EvenRows.Graph.order_forty_two
#print axioms TasakaFour.EvenRows.Graph.double_of_twenty_one
#print axioms TasakaFour.EvenRows.Graph.network_of_sphere
#print axioms TasakaFour.EvenRows.Graph.network_of_double_failure
#print axioms TasakaFour.EvenRows.Graph.iso_network
#print axioms TasakaSpec.linear_failure_network
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D21.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D22.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D23.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.D24.kill
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.dilate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.exists_peak
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.four_le
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.eight_le
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.rest_le
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.jump
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.contract
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.eventually_small
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.dilate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.exists_peak
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.patch
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.left
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.right
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.lower
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.reflected
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.difference
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.exclude
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.eventually
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.advance
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.absorb
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.Sector.level
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.inner
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.outer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.uniform
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.intervals
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.initial
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.endpoints
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.locate
#print axioms TasakaFour.EvenRows.Graph.noResidue_twentyFour
#print axioms TasakaFour.EvenRows.Graph.order_fifty
#print axioms TasakaFour.EvenRows.Graph.double_of_twenty_five
#print axioms TasakaFour.EvenRows.Graph.wall_tests
#print axioms TasakaFour.EvenRows.Graph.boundary_of_network
#print axioms TasakaFour.EvenRows.Graph.boundary_of_double_failure
#print axioms TasakaFour.EvenRows.Graph.iso_boundary
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.center
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.response_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.even_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.symmetric
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.trace_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover_open
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.small_response
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.center_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.center_value
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.local_signal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.cross_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.cross_skew
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.response_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover_cross
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.diagonal_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.triangle_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.triangle_signal
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_triangle
#print axioms TasakaFour.EvenRows.Graph.double_of_triangle
#print axioms TasakaFour.EvenRows.Graph.center_tests
#print axioms TasakaFour.EvenRows.Graph.triangle_of_boundary
#print axioms TasakaFour.EvenRows.Graph.iso_triangle
#print axioms TasakaSpec.linear_failure_boundary
#print axioms TasakaSpec.linear_failure_triangle
#print axioms TasakaSpec.linear_of_tail_and_triangle
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Row.raise
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.shifted
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.middle
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.interpolate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.gap
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.layer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.line
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.slice_scale
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.four_cap
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.decompose
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.front_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.mid_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.near_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.width
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.width_all
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.polynomial_width
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.reciprocal_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.paired_axes
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.three_roots
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.low_slice
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.plane_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.order_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.remove_plane
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.no_high_power
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.vanishing
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.transpose_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.has_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.shifted_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.leading_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.binary_gap
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.transverse_tip
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.transverse
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.ninth
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.no_high_delta
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.vanishingV
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.pair_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.weighted_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.unweight
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.diagonal_gain
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.other_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.count_three
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.four_lines
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.paired_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.mirror_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.readV
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.lowV
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.below
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.separate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.cover
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.determined
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.witness
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_coefficients
#print axioms TasakaFour.EvenRows.Graph.double_of_coefficients
#print axioms TasakaFour.EvenRows.Graph.reflection_of_triangle
#print axioms TasakaFour.EvenRows.Graph.iso_reflection
#print axioms TasakaFour.EvenRows.Graph.exclude_reflection
#print axioms TasakaSpec.linear_failure_reflection
#print axioms TasakaSpec.linear_of_tail_and_coefficients
#print axioms TasakaSpec.linear_of_tail_and_reflection
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.lift_base
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.filtered
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Head.mul
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.hMode
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mono_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.band_mode
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.unavailable
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.layer_head
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.dressed_head
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.identify
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.laws
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.pair_formula
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.gain_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.read_gap
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.gap_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.outer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.pivot
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.tangent
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.balance_moment
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strip_lines
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.fan_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.fan_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.t_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.x_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.inside
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.at_layer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.restore
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sparse_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sparse_unique
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sub_four
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.rem_head
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.first_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.base_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.next_band
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.choose_three
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.read_two
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.next_head
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.shifted
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.pair_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sample_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.first_relation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.constant_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.slope_power
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.scan_eight
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.slope_probe
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.propagate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.lower_diff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.diff_poly
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.weighted_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.weights_ok
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.certify_sound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve00
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve01
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve02
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve03
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve10
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve11
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve13
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve20
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve21
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve22
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve23
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve30
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve31
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve32
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.curve33
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.obstruct_ne
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.invert
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.plain_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.plain_row
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.match_plain
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.kill_deep
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.plain_signal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.transfer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.project
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.four_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mixed_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.combined_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.earliest
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mixed_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mixed_witness
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.tu_mixed
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.no_TU
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.interval_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.level_row
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.radius_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.level_test
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.ridge_max
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.nearby
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.separated
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.variation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.joint_variation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.axis_step
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.gain_two
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_normal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_scale
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_sym
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_odd
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.rigid
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.uneven
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_fail
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.rule12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strict_four
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strict_layer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strong_outer
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_sparse
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_layers
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_mixed
#print axioms TasakaFour.EvenRows.Graph.no_TU_all
#print axioms TasakaFour.EvenRows.Graph.double_of_layers
#print axioms TasakaFour.EvenRows.Graph.layer_of_reflection
#print axioms TasakaFour.EvenRows.Graph.iso_layer
#print axioms TasakaFour.EvenRows.Graph.exclude_layer
#print axioms TasakaSpec.linear_failure_layer
#print axioms TasakaSpec.linear_of_tail_and_layers
#print axioms TasakaSpec.linear_of_tail_and_local_layers
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.Slope_power
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.scan_sixteen
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.term
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.slope_probe
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.even_test
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.Pack.mul
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.Pack.pow
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unpack
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.digit_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.wave_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.source_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.probe_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.read_raw
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.certify_sound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.limits
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.size
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok0
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok1
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok2
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok3
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok4
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok5
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok6
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok7
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok8
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok9
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok10
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok11
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok13
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok14
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ok15
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.dot_eval
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.vanishes
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.positive
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.injective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.matrix_ok
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.interpret
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot0
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot2
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot4
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot15
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot1
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot3
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot5
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot6
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot7
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot8
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot9
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot10
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot11
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot13
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot14
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ready
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.eliminate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.first
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.vanish_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.represent
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.read_series
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.layer_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.before_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.zero_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.vanishing
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.locate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.distinct
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.split_term
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.split_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.collapse
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.recovery
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.independent
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mixed_identity
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.eight_layers
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.late_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.no_thin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.witness
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.short_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unit_arc
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ang_interval
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.arc_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.chart_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.cut_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.thin_of_rectangle
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.on_arc
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.local_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bend
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.local_bend
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.source_frame
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.source_top
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.face_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.swap
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.edge_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.trim_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.small_trim
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.seven_layers
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.origin16
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.iff16
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_jets
#print axioms TasakaFour.EvenRows.Graph.double_of_jets
#print axioms TasakaFour.EvenRows.Graph.jet_of_layer
#print axioms TasakaFour.EvenRows.Graph.iso_jet
#print axioms TasakaFour.EvenRows.Graph.exclude_jet
#print axioms TasakaSpec.linear_failure_jet
#print axioms TasakaSpec.linear_of_tail_and_jets
#print axioms TasakaSpec.linear_of_tail_and_short
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.spare_ok
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.spare_pos
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.spare_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.factor_ne
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.amend_obs
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.operator_bijective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.fill_rest
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.complete_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.complete
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mode_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.series_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.reading_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.row_zero_relation
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pass_origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.recover12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.free_origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pass_unequal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.free12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_cubic
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.move_mode
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.high_push
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.high_ridge
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_extension
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.barrier_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.barrier_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.lines_hit
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.lines_miss
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bump_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bump_before
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.change_at
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.interpolate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.adjust
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.differs12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bend_of_wide
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.local_model
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.rays_sep
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ridge_origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ray_sign
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.fail_balance
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ray_joint
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pass_congr
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.fit_pattern
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.window_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.insufficient
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.solution_tests
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.no_partial_implication
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mono_times
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unit_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.correct
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unit_lift
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.count_pts
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.off_sample
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_grade
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_unit
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_off
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_ridge
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.shift_early
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.shift_impossible
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.perturb
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_values
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.realize
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.same_low
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.any_samples
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.network_tests
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.finite_obstruction
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.necessary_samples
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.split12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mixed12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.iff_mixed12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.origin_or_more
#print axioms TasakaSpec.linear_iff_split
#print axioms TasakaSpec.linear_of_tail_and_grade
#print axioms TasakaSpec.linear_failure_sphere
#print axioms TasakaFour.rank_defect
#print axioms TasakaFour.global_iff_lie_lower
#print axioms TasakaFour.Packed.certifiedLie
#print axioms TasakaSpec.checked
#print axioms TasakaSpec.checkedEquiv_apply
#print axioms TasakaSpec.checked_surjective
#print axioms TasakaSpec.linear_iff_remaining
end TasakaSpec
