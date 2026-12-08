import Redundancy.Bridge.OtherSystems
import Redundancy.Bridge.Spare
import Redundancy.Bridge.ReleasedVariables
import Redundancy.Bridge.XorNarrow
import Redundancy.Bridge.BoundedDefinitions
import Redundancy.Bridge.Hosting
import Redundancy.Bridge.SpareSystems
import Redundancy.Bridge.XorSmallDomain
import Redundancy.Bridge.XorEveryRhs
import Redundancy.Bridge.XorSRReleased
import Redundancy.Bridge.MultiplicativeDepth
import Redundancy.Bridge.MixedDefinitions
import Redundancy.Bridge.ProjectedRuns
import Redundancy.Bridge.WeightedDRAT
import Redundancy.Bridge.Barrier
import Redundancy.Bridge.Answers
import Redundancy.InPlace.ConstantSpare
import Redundancy.InPlace.OneSpareEquivalence
import Redundancy.InPlace.OwnNames
import Redundancy.InPlace.Collapse
import Redundancy.InPlace.SubstitutionRedundancy
import Redundancy.Bridge.DnfResolution
import Redundancy.Bridge.DnfResolutionBC
import Redundancy.Bridge.Frege
import Redundancy.Bridge.NonSimulation

/-!
# The theorems, proved

Each theorem has as its type the proposition of the same name in `Statement.lean`. The proofs are
in the library; `Redundancy/Bridge/Main.lean` translates between the definitions of
`Definitions/` and `PaperDefinitions.lean` and those of the library.
-/

namespace Redundancy

theorem random3Xor_lowerBounds : Random3XorLowerBounds := Bridge.random3Xor_lowerBounds

theorem randomRegular3Cnf_lowerBounds : RandomRegular3CnfLowerBounds :=
    Bridge.randomRegular3Cnf_lowerBounds

theorem randomRegular3Cnf_deletionLowerBounds : RandomRegular3CnfDeletionLowerBounds :=
    Bridge.randomRegular3Cnf_deletionLowerBounds

theorem randomRegular3Cnf_releaseLowerBounds : RandomRegular3CnfFreedVariableLowerBounds :=
    Bridge.randomRegular3Cnf_releaseLowerBounds

theorem randomRegular3Cnf_resLinLowerBound : RandomRegular3CnfResLinLowerBound :=
  Bridge.randomRegular3Cnf_resLinLowerBound

theorem randomRegular3Cnf_ratResLinLowerBound : RandomRegular3CnfRatResLinLowerBound :=
  Bridge.randomRegular3Cnf_ratResLinLowerBound

theorem randomRegular3Cnf_pcLowerBound : RandomRegular3CnfPCLowerBound :=
  Bridge.randomRegular3Cnf_pcLowerBound

theorem randomRegular3Cnf_boundedERLowerBound : RandomRegular3CnfBoundedERLowerBound :=
  Bridge.randomRegular3Cnf_boundedERLowerBound

theorem simpleRegular_characterisation : SimpleRegularCharacterisation :=
    Bridge.simpleRegular_characterisation

theorem simpleRegular_exists : SimpleRegularExists := Bridge.simpleRegular_exists

theorem configurationModel_fibres : ConfigurationModelFibres := Bridge.configurationModel_fibres

theorem xor3_polynomialDRAT : Xor3PolynomialDRAT := Bridge.xor3_polynomialDRAT

theorem xor3_polynomialDBC : Xor3PolynomialDBC := Bridge.xor3_polynomialDBC

theorem dbcSimulatesDRAT : DBCSimulatesDRAT := Bridge.dbcSimulatesDRAT

theorem drat_to_inPlace : DRATToInPlace := Bridge.drat_to_inPlace

theorem drat_to_inPlace_twoSpare : DRATToInPlaceTwoSpare := Bridge.drat_to_inPlace_twoSpare

theorem inPlace_twoSpare_to_drat : InPlaceTwoSpareToDRAT := Bridge.inPlace_twoSpare_to_drat

theorem widthTwoDRAT_simulates_drat : WidthTwoDRATSimulatesDRAT := Bridge.widthTwoDRAT_simulates_drat

theorem drat_iff_inPlace_oneSpare : DRATIffInPlaceOneSpare := Bridge.drat_iff_inPlace_oneSpare

theorem inPlace_to_drat : InPlaceToDRAT := Bridge.inPlace_to_drat

theorem dratSimulatesDSR : DRATSimulatesDSR := Bridge.dratSimulatesDSR

theorem dratSimulatesDNFResolution : DRATSimulatesDNFResolution :=
    Bridge.dratSimulatesDNFResolution

theorem dnfResolutionSound : DNFResolutionSound := Bridge.dnfResolutionSound

theorem fewPivotsToDNFResolution : FewPivotsToDNFResolution := Bridge.fewPivotsToDNFResolution

theorem dratSimulatesDNFResolution_everyFormula : DRATSimulatesDNFResolutionEveryFormula :=
    Bridge.dratSimulatesDNFResolution_everyFormula

theorem dnfCostDRAT_poly : DNFCostDRATPoly := Bridge.dnfCostDRAT_poly

theorem dbcSimulatesDNFResolution : DBCSimulatesDNFResolution := Bridge.dbcSimulatesDNFResolution

theorem dnfCostDBC_poly : DNFCostDBCPoly := Bridge.dnfCostDBC_poly

theorem bruteForceRefutation : BruteForceRefutation := Bridge.bruteForceRefutation

theorem resKIsDNFResolution : ResKIsDNFResolution := Bridge.resKIsDNFResolution

theorem dbcSimulatesResK : DBCSimulatesResK := Bridge.dbcSimulatesResK

theorem dsrSimulatesER_iff_drat : DsrSimulatesERIffDrat := Bridge.dsrSimulatesER_iff_drat

theorem dratSimulatesER_iff_inPlace : DratSimulatesERIffInPlace :=
    Bridge.dratSimulatesER_iff_inPlace

theorem dratSimulatesER_iff_spare : DratSimulatesERIffSpare := Bridge.dratSimulatesER_iff_spare

theorem dratSimulatesER_iff_unpad : DratSimulatesERIffUnpad := Bridge.dratSimulatesER_iff_unpad

theorem pad_of_er : PadOfER := Bridge.pad_of_er

theorem pad_isSpare : PadIsSpare := Bridge.pad_isSpare

theorem collapsePadding : CollapsePadding := Bridge.collapsePadding

theorem unpadFrozen : UnpadFrozen := Bridge.unpadFrozen

theorem pool_lowerBound : PoolLowerBound := Bridge.pool_lowerBound

theorem random3Xor_impliedDeletionLowerBounds : Random3XorImpliedDeletionLowerBounds :=
  Bridge.random3Xor_impliedDeletionLowerBounds

theorem random3Xor_upperBounds : Random3XorUpperBounds := Bridge.random3Xor_upperBounds

theorem srSeparatedFromPR : SRSeparatedFromPR := Bridge.srSeparatedFromPR

theorem ruleHierarchy : RuleHierarchy := Bridge.ruleHierarchy

theorem soundAndComplete : SoundAndComplete := Bridge.soundAndComplete

theorem spareVariables_lowerBound : SpareVariablesLowerBound :=
  Bridge.spareVariablesLowerBound

theorem random3Xor_spareVariableLowerBounds : Random3XorSpareVariableLowerBounds :=
  Bridge.random3Xor_spareVariableLowerBounds

theorem randomRegular3Cnf_spareVariableLowerBounds : RandomRegular3CnfSpareVariableLowerBounds :=
  Bridge.randomRegular3Cnf_spareVariableLowerBounds

theorem rup_davisPutnam : RupDavisPutnam := Bridge.rupDavisPutnam

theorem eliminate_spareVariable : EliminateSpareVariable := Bridge.eliminateSpareVariable

theorem xor_releasedOfBoundedDeletion : XorReleasedOfBoundedDeletion :=
  Bridge.xor_releasedOfBoundedDeletion

theorem randomRegular3Cnf_releasedCoreLowerBounds : RandomRegular3CnfReleasedCoreLowerBounds :=
  Bridge.randomRegular3Cnf_releasedCoreLowerBounds

theorem randomRegular3Cnf_residualUnsat : RandomRegular3CnfResidualUnsat :=
  Bridge.randomRegular3Cnf_residualUnsat

theorem randomRegular3Cnf_registerLowerBounds : RandomRegular3CnfRegisterLowerBounds :=
  Bridge.randomRegular3Cnf_registerLowerBounds

theorem registers_generaliseOneAtATime : RegistersGeneraliseOneAtATime :=
  Bridge.registers_generaliseOneAtATime

theorem random3Xor_releasedRATLowerBounds : Random3XorReleasedRATLowerBounds :=
  Bridge.random3Xor_releasedRATLowerBounds

theorem narrowSPR_isNarrow : NarrowSPRIsNarrow := Bridge.narrowSPR_isNarrow

theorem random3Xor_narrowDeletionLowerBounds : Random3XorNarrowDeletionLowerBounds :=
  Bridge.random3Xor_narrowDeletionLowerBounds

theorem random3Xor_narrowReleasedLowerBounds : Random3XorNarrowReleasedLowerBounds :=
  Bridge.random3Xor_narrowReleasedLowerBounds

theorem random3Xor_farRightHandSides : Random3XorFarRightHandSides :=
  Bridge.random3Xor_farRightHandSides

theorem randomRegular3Cnf_inPlaceBoundedLowerBound : RandomRegular3CnfInPlaceBoundedLowerBound :=
  Bridge.randomRegular3Cnf_inPlaceBoundedLowerBound

theorem inPlaceERLabelled_sound : InPlaceERLabelledSound := Bridge.inPlaceERLabelled_sound

theorem inPlaceERLabelled_complete : InPlaceERLabelledComplete := Bridge.inPlaceERLabelled_complete

theorem affineInPlace_degreeOne : AffineInPlaceDegreeOne := Bridge.affineInPlace_degreeOne

theorem boundedERDegree_linear : BoundedERDegreeLinear := Bridge.boundedERDegree_linear

theorem randomRegular3Cnf_resPCLowerBound : RandomRegular3CnfResPCLowerBound :=
  Bridge.randomRegular3Cnf_resPCLowerBound

theorem randomRegular3Cnf_erProxyLowerBound : RandomRegular3CnfERProxyLowerBound :=
  Bridge.randomRegular3Cnf_erProxyLowerBound

theorem exactIsProxy : ExactIsProxy := Bridge.exactIsProxy

theorem proxyStrict : ProxyStrict := Bridge.proxyStrict

theorem evacuateRestore : EvacuateRestore := Bridge.evacuateRestore

theorem hostingSimulation : HostingSimulation := Bridge.hostingSimulation

theorem hostedERInDRAT : HostedERInDRAT := Bridge.hostedERInDRAT

theorem hostingLimit : HostingLimit := Bridge.hostingLimit

theorem hostedInDRAT : HostedInDRAT := Bridge.hostedInDRAT

theorem hostedInDRATCubic : HostedInDRATCubic := Bridge.hostedInDRATCubic

theorem spareHostedInDRAT : SpareHostedInDRAT := Bridge.spareHostedInDRAT

theorem roomyERInDRAT : RoomyERInDRAT := Bridge.roomyERInDRAT

theorem roomOfBoundedOccurrence : RoomOfBoundedOccurrence := Bridge.roomOfBoundedOccurrence

theorem random3Xor_sprDeletion : Random3XorSPRDeletion := Bridge.random3Xor_sprDeletion

theorem random3Xor_mixedDeletion : Random3XorMixedDeletion := Bridge.random3Xor_mixedDeletion

theorem random3Xor_mixedDeletionEveryRhs : Random3XorMixedDeletionEveryRhs :=
  Bridge.random3Xor_mixedDeletionEveryRhs

theorem random3Xor_prDeletionEveryRhs : Random3XorPRDeletionEveryRhs :=
  Bridge.random3Xor_prDeletionEveryRhs

theorem random3Xor_mixedReadsDeletionEveryRhs : Random3XorMixedReadsDeletionEveryRhs :=
  Bridge.random3Xor_mixedReadsDeletionEveryRhs

theorem random3Xor_srDeletionEveryRhs : Random3XorSRDeletionEveryRhs :=
  Bridge.random3Xor_srDeletionEveryRhs

theorem spareVariables_lowerBound_sr : SpareVariablesLowerBoundSR :=
  Bridge.spareVariablesLowerBoundSR

theorem randomRegular3Cnf_inPlaceMulDepthLowerBound : RandomRegular3CnfInPlaceMulDepthLowerBound :=
  Bridge.randomRegular3Cnf_inPlaceMulDepthLowerBound

theorem randomRegular3Cnf_inPlaceMixedLowerBound : RandomRegular3CnfInPlaceMixedLowerBound :=
  Bridge.randomRegular3Cnf_inPlaceMixedLowerBound

theorem randomRegular3Cnf_projectedLowerBound : RandomRegular3CnfProjectedLowerBound :=
  Bridge.randomRegular3Cnf_projectedLowerBound

theorem affine_krun : AffineKRun := Bridge.affine_krun

theorem randomRegular3Cnf_weightedDRATLowerBound : RandomRegular3CnfWeightedDRATLowerBound :=
  Bridge.randomRegular3Cnf_weightedDRATLowerBound

theorem eliminate_spareVariable_strong : EliminateSpareVariableStrong :=
  Bridge.eliminateSpareVariableStrong

theorem barrier : Barrier := Bridge.barrier

-- Soundness of the comparison systems.

theorem lkSound : LKSound := Bridge.lkSound

theorem erSound : ERSound := Bridge.erSound

theorem treeResLinSound : TreeResLinSound := Bridge.treeResLinSound

-- Answers to the questions of Buss and Thapen.

theorem srDoesNotSimulateLK : SRDoesNotSimulateLK := Bridge.srDoesNotSimulateLK

theorem sprNotPolyOn3Xor : SPRNotPolyOn3Xor := Bridge.sprNotPolyOn3Xor

-- A Frege system: soundness, implicational completeness, simulation of LK, Proposition 11(a) and question 1 for Frege.

theorem fregeRulesSound : FregeRulesSound := Bridge.fregeRulesSound

theorem fregeImplicationallyComplete : FregeImplicationallyComplete :=
  Bridge.fregeImplicationallyComplete

theorem fregeSound : FregeSound := Bridge.fregeSound

theorem fregeSimulatesLK : FregeSimulatesLK := Bridge.fregeSimulatesLK

theorem random3Xor_fregeUpperBound : Random3XorFregeUpperBound :=
  Bridge.random3Xor_fregeUpperBound

theorem srDoesNotSimulateFrege : SRDoesNotSimulateFrege := Bridge.srDoesNotSimulateFrege

-- Question 1 with the bound q(n + |F| + s), the size measure of the simulation statements.

theorem srDoesNotSimulateLKStrong : SRDoesNotSimulateLKStrong :=
  Bridge.srDoesNotSimulateLKStrong

theorem srDoesNotSimulateFregeStrong : SRDoesNotSimulateFregeStrong :=
  Bridge.srDoesNotSimulateFregeStrong

theorem noRuleSimulatesLK : NoRuleSimulatesLK := Bridge.noRuleSimulatesLK

theorem noRuleSimulatesFrege : NoRuleSimulatesFrege := Bridge.noRuleSimulatesFrege

-- The closed form of the bounds of Theorems 4(a) and 5.

theorem eliminationBlowup_closedForm : EliminationBlowupClosedForm :=
  Bridge.eliminationBlowup_closedForm

end Redundancy
