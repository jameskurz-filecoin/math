module
import TSP

/-! Run with `lake env lean Audit.lean`. -/

-- Paper 07: Degree-cut 187/128, cubic line graphs 7/6 & 17/15, diamonds, gluing, root certificates
#print axioms TSP.determinantBound
#print axioms TSP.Graph.parity_strong
#print axioms TSP.Graph.degreeCut187
#print axioms TSP.Planar.flip_lemma
#print axioms TSP.Planar.Quad.fourThirds
#print axioms TSP.Planar.regularFourThirds
#print axioms TSP.Planar.Tri.sevenSixths
#print axioms TSP.Planar.Tri.seventeenTwelfths

-- Interfaces
#print axioms TSP.Law.tight
#print axioms TSP.Law.restrictTo
#print axioms TSP.Law.joint_avg
#print axioms TSP.Graph.sum_bit
#print axioms TSP.Graph.PolytopeFacts.matching

-- CubicSevenSixths
#print axioms TSP.Graph.Cubic.counts
#print axioms TSP.Graph.Cubic.feasible
#print axioms TSP.Graph.Cubic.matchingLaw
#print axioms TSP.Graph.Cubic.fourCut
#print axioms TSP.Graph.Cubic.fiveCut
#print axioms TSP.Graph.Cubic.deletionLaw
#print axioms TSP.Graph.Cubic.endpoints
#print axioms TSP.Graph.Cubic.triple
#print axioms TSP.Graph.Cubic.flipAt
#print axioms TSP.Graph.Cubic.cutSum
#print axioms TSP.Graph.Cubic.crossEq
#print axioms TSP.Graph.Cubic.localRule
#print axioms TSP.Graph.Cubic.tour
#print axioms TSP.Graph.Cubic.pairSum
#print axioms TSP.Graph.Cubic.conditional
#print axioms TSP.Graph.Cubic.cpc
#print axioms TSP.Graph.Cubic.cpcFiveTwelfths
#print axioms TSP.Graph.Cubic.cpcThirteenThirtieths
#print axioms TSP.Graph.Cubic.sevenSixths
#print axioms TSP.Graph.Cubic.seventeenFifteenths

-- BergeFaces
#print axioms TSP.Planar.MixedFaces.uniquePartner
#print axioms TSP.Planar.MixedFaces.missing
#print axioms TSP.Planar.MixedFaces.forest
#print axioms TSP.Planar.MixedFaces.covered
#print axioms TSP.Planar.MixedFaces.cpc
#print axioms TSP.Planar.MixedFaces.fourThirds

-- Split-Edmonds
#print axioms TSP.Graph.Split.cubic
#print axioms TSP.Graph.Split.bridgeless
#print axioms TSP.Graph.Split.feasible
#print axioms TSP.Graph.Split.matchingLaw
#print axioms TSP.Graph.Split.pairCount
#print axioms TSP.Graph.Split.degrees
#print axioms TSP.Graph.Split.lemmaS
#print axioms TSP.Graph.Split.tour
#print axioms TSP.Graph.Split.theoremTPlus
#print axioms TSP.Graph.Split.theoremT
#print axioms TSP.Graph.Split.corollaryT1
#print axioms TSP.Graph.Split.corollaryT2

-- Face order, rooted substitution, and cubic obstruction
#print axioms TSP.Planar.Tetra.fourThirds
#print axioms TSP.Planar.FaceOrder.fourThirds
#print axioms TSP.Graph.Split.PortLift.lift
#print axioms TSP.Graph.Split.PortLift.fromT
#print axioms TSP.Graph.Split.Thirds.Trace.uniform
#print axioms TSP.Graph.Split.Thirds.Patch.lift
#print axioms TSP.Theta.Chains.lower
#print axioms TSP.Theta.Diamonds.noSevenSixths
#print axioms TSP.Theta.Diamonds.cubic
#print axioms TSP.Theta.Diamonds.simpleBase
#print axioms TSP.Theta.Diamonds.simpleLine
#print axioms TSP.Theta.Diamonds.isLine
#print axioms TSP.Theta.Diamonds.bridgeless
#print axioms TSP.Theta.Diamonds.metricPrices

-- Rooted 3-color certificates and examples
#print axioms TSP.Planar.xorThirds
#print axioms TSP.Planar.xorBound
#print axioms TSP.Planar.pairPeel
#print axioms TSP.Planar.Pivot.fourThirds
#print axioms TSP.Routing.lift
#print axioms TSP.Routing.dominating
#print axioms TSP.Routing.factorTrees
#print axioms TSP.Routing.tables
#print axioms TSP.Routing.straight
#print axioms TSP.Routing.crossing
#print axioms TSP.Routing.treeLabels
#print axioms TSP.Graph.prescribed
#print axioms TSP.Graph.Cubic.reserved
#print axioms TSP.Graph.Cubic.rootChoice
#print axioms TSP.Graph.Ports.noSingle
#print axioms TSP.Graph.Ports.route
#print axioms TSP.Graph.Cubic.allPairings
#print axioms TSP.RootExamples.petersenLine
#print axioms TSP.RootExamples.petersenAll
#print axioms TSP.RootExamples.truncatedLine
#print axioms TSP.RootExamples.truncatedAll

-- Unit-edge lifting and Hamiltonian decompositions
#print axioms TSP.UnitLift.Split.lift_tour
#print axioms TSP.UnitLift.Split.lift_law
#print axioms TSP.UnitLift.Split.fourThirds
#print axioms TSP.UnitLift.hamDecomp_gap

-- Paper 06A: Planar 4-port gluing, digon chains, and concrete antiprism full-simplex theorem
#check TSP.Wave17.explicit_four_port_coupling
#check TSP.Wave17.delta7_universal_vertex_replacement
#check TSP.Wave17.digon_chain_exact_polytope
#check TSP.Wave17.digon_chain_universal_stretching
#check TSP.Wave17.digon_chain_strict_nesting
#check TSP.Wave17.antiprism_P1_half
#check TSP.Wave17.antiprism_J_exact_half
#check TSP.Wave17.antiprism_full_simplex
#check TSP.Wave17.antiprism_full_simplex_convex
#print axioms TSP.Wave17.explicit_four_port_coupling
#print axioms TSP.Wave17.delta7_universal_vertex_replacement
#print axioms TSP.Wave17.digon_chain_exact_polytope
#print axioms TSP.Wave17.digon_chain_universal_stretching
#print axioms TSP.Wave17.digon_chain_strict_nesting
#print axioms TSP.Wave17.antiprism_P1_half
#print axioms TSP.Wave17.antiprism_J_exact_half
#print axioms TSP.Wave17.antiprism_full_simplex
#print axioms TSP.Wave17.antiprism_full_simplex_convex

-- Paper 06A: SP Closing Law (G_p, Recipes A/B, chain closure) and 15-state 2-ECSS fixed point
#check TSP.Wave20.seriesFrame_portMonos
#check TSP.Wave20.parallelFrame_portMonos
#check TSP.Wave20.inGp_iff_convexHull_fiveVertices
#check TSP.Wave20.recipeA_valid
#check TSP.Wave20.recipeB_valid
#check TSP.Wave20.sp_closing_law_chain_closure
#check TSP.Wave20.muStar_fixed_point_H
#check TSP.Wave20.muStar_fixed_point_V
#check TSP.Wave20.sp2ECSS_muStar_realizable
#print axioms TSP.Wave20.seriesFrame_portMonos
#print axioms TSP.Wave20.parallelFrame_portMonos
#print axioms TSP.Wave20.inGp_iff_convexHull_fiveVertices
#print axioms TSP.Wave20.recipeA_valid
#print axioms TSP.Wave20.recipeB_valid
#print axioms TSP.Wave20.sp_closing_law_chain_closure
#print axioms TSP.Wave20.muStar_fixed_point_H
#print axioms TSP.Wave20.muStar_fixed_point_V
#print axioms TSP.Wave20.sp2ECSS_muStar_realizable

-- Check every exported declaration in the TSP library for strictly standard axioms.
open Lean in
set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TSP).isPrefixOf mod then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{decl} depends on unexpected dependency {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No library declarations found"
  logInfo m!"Checked dependencies of {checked} library declarations"
