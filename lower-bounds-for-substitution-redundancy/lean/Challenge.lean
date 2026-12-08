import Statement

/-!
# The theorems, with the proofs left open

The theorems of `Solution.lean` with `sorry` in place of their proofs, for a tool that compares
the statements proved in `Solution.lean` with the statements of this file (`comparator.json`).
This file imports `Statement.lean` alone, nothing imports it, it is not part of the default
build target, and it is the only file of the repository that contains `sorry`.
-/

namespace Redundancy

theorem random3Xor_lowerBounds : Random3XorLowerBounds := by
  sorry

theorem randomRegular3Cnf_lowerBounds : RandomRegular3CnfLowerBounds := by
  sorry

theorem randomRegular3Cnf_deletionLowerBounds : RandomRegular3CnfDeletionLowerBounds := by
  sorry

theorem randomRegular3Cnf_releaseLowerBounds : RandomRegular3CnfFreedVariableLowerBounds := by
  sorry

theorem randomRegular3Cnf_resLinLowerBound : RandomRegular3CnfResLinLowerBound := by
  sorry

theorem randomRegular3Cnf_ratResLinLowerBound : RandomRegular3CnfRatResLinLowerBound := by
  sorry

theorem randomRegular3Cnf_pcLowerBound : RandomRegular3CnfPCLowerBound := by
  sorry

theorem randomRegular3Cnf_boundedERLowerBound : RandomRegular3CnfBoundedERLowerBound := by
  sorry

theorem simpleRegular_characterisation : SimpleRegularCharacterisation := by
  sorry

theorem simpleRegular_exists : SimpleRegularExists := by
  sorry

theorem configurationModel_fibres : ConfigurationModelFibres := by
  sorry

theorem xor3_polynomialDRAT : Xor3PolynomialDRAT := by
  sorry

theorem xor3_polynomialDBC : Xor3PolynomialDBC := by
  sorry

theorem dbcSimulatesDRAT : DBCSimulatesDRAT := by
  sorry

theorem drat_to_inPlace : DRATToInPlace := by
  sorry

theorem drat_to_inPlace_twoSpare : DRATToInPlaceTwoSpare := by
  sorry

theorem inPlace_twoSpare_to_drat : InPlaceTwoSpareToDRAT := by
  sorry

theorem widthTwoDRAT_simulates_drat : WidthTwoDRATSimulatesDRAT := by
  sorry

theorem drat_iff_inPlace_oneSpare : DRATIffInPlaceOneSpare := by
  sorry

theorem inPlace_to_drat : InPlaceToDRAT := by
  sorry

theorem dratSimulatesDSR : DRATSimulatesDSR := by
  sorry

theorem dratSimulatesDNFResolution : DRATSimulatesDNFResolution := by
  sorry

theorem dnfResolutionSound : DNFResolutionSound := by
  sorry

theorem fewPivotsToDNFResolution : FewPivotsToDNFResolution := by
  sorry

theorem dratSimulatesDNFResolution_everyFormula : DRATSimulatesDNFResolutionEveryFormula := by
  sorry

theorem dnfCostDRAT_poly : DNFCostDRATPoly := by
  sorry

theorem dbcSimulatesDNFResolution : DBCSimulatesDNFResolution := by
  sorry

theorem dnfCostDBC_poly : DNFCostDBCPoly := by
  sorry

theorem bruteForceRefutation : BruteForceRefutation := by
  sorry

theorem resKIsDNFResolution : ResKIsDNFResolution := by
  sorry

theorem dbcSimulatesResK : DBCSimulatesResK := by
  sorry

theorem dsrSimulatesER_iff_drat : DsrSimulatesERIffDrat := by
  sorry

theorem dratSimulatesER_iff_inPlace : DratSimulatesERIffInPlace := by
  sorry

theorem dratSimulatesER_iff_spare : DratSimulatesERIffSpare := by
  sorry

theorem dratSimulatesER_iff_unpad : DratSimulatesERIffUnpad := by
  sorry

theorem pad_of_er : PadOfER := by
  sorry

theorem pad_isSpare : PadIsSpare := by
  sorry

theorem collapsePadding : CollapsePadding := by
  sorry

theorem unpadFrozen : UnpadFrozen := by
  sorry

theorem pool_lowerBound : PoolLowerBound := by
  sorry

theorem random3Xor_impliedDeletionLowerBounds : Random3XorImpliedDeletionLowerBounds := by
  sorry

theorem random3Xor_upperBounds : Random3XorUpperBounds := by
  sorry

theorem srSeparatedFromPR : SRSeparatedFromPR := by
  sorry

theorem ruleHierarchy : RuleHierarchy := by
  sorry

theorem soundAndComplete : SoundAndComplete := by
  sorry

theorem spareVariables_lowerBound : SpareVariablesLowerBound := by
  sorry

theorem random3Xor_spareVariableLowerBounds : Random3XorSpareVariableLowerBounds := by
  sorry

theorem randomRegular3Cnf_spareVariableLowerBounds : RandomRegular3CnfSpareVariableLowerBounds := by
  sorry

theorem rup_davisPutnam : RupDavisPutnam := by
  sorry

theorem eliminate_spareVariable : EliminateSpareVariable := by
  sorry

theorem xor_releasedOfBoundedDeletion : XorReleasedOfBoundedDeletion := by
  sorry

theorem randomRegular3Cnf_releasedCoreLowerBounds : RandomRegular3CnfReleasedCoreLowerBounds := by
  sorry

theorem randomRegular3Cnf_residualUnsat : RandomRegular3CnfResidualUnsat := by
  sorry

theorem randomRegular3Cnf_registerLowerBounds : RandomRegular3CnfRegisterLowerBounds := by
  sorry

theorem registers_generaliseOneAtATime : RegistersGeneraliseOneAtATime := by
  sorry

theorem random3Xor_releasedRATLowerBounds : Random3XorReleasedRATLowerBounds := by
  sorry

theorem narrowSPR_isNarrow : NarrowSPRIsNarrow := by
  sorry

theorem random3Xor_narrowDeletionLowerBounds : Random3XorNarrowDeletionLowerBounds := by
  sorry

theorem random3Xor_narrowReleasedLowerBounds : Random3XorNarrowReleasedLowerBounds := by
  sorry

theorem random3Xor_farRightHandSides : Random3XorFarRightHandSides := by
  sorry

theorem randomRegular3Cnf_inPlaceBoundedLowerBound : RandomRegular3CnfInPlaceBoundedLowerBound := by
  sorry

theorem inPlaceERLabelled_sound : InPlaceERLabelledSound := by
  sorry

theorem inPlaceERLabelled_complete : InPlaceERLabelledComplete := by
  sorry

theorem affineInPlace_degreeOne : AffineInPlaceDegreeOne := by
  sorry

theorem boundedERDegree_linear : BoundedERDegreeLinear := by
  sorry

theorem randomRegular3Cnf_resPCLowerBound : RandomRegular3CnfResPCLowerBound := by
  sorry

theorem randomRegular3Cnf_erProxyLowerBound : RandomRegular3CnfERProxyLowerBound := by
  sorry

theorem exactIsProxy : ExactIsProxy := by
  sorry

theorem proxyStrict : ProxyStrict := by
  sorry

theorem evacuateRestore : EvacuateRestore := by
  sorry

theorem hostingSimulation : HostingSimulation := by
  sorry

theorem hostedERInDRAT : HostedERInDRAT := by
  sorry

theorem hostingLimit : HostingLimit := by
  sorry

theorem hostedInDRAT : HostedInDRAT := by
  sorry

theorem hostedInDRATCubic : HostedInDRATCubic := by
  sorry

theorem spareHostedInDRAT : SpareHostedInDRAT := by
  sorry

theorem roomyERInDRAT : RoomyERInDRAT := by
  sorry

theorem roomOfBoundedOccurrence : RoomOfBoundedOccurrence := by
  sorry

theorem random3Xor_sprDeletion : Random3XorSPRDeletion := by
  sorry

theorem random3Xor_mixedDeletion : Random3XorMixedDeletion := by
  sorry

theorem random3Xor_mixedDeletionEveryRhs : Random3XorMixedDeletionEveryRhs := by
  sorry

theorem random3Xor_prDeletionEveryRhs : Random3XorPRDeletionEveryRhs := by
  sorry

theorem random3Xor_mixedReadsDeletionEveryRhs : Random3XorMixedReadsDeletionEveryRhs := by
  sorry

theorem random3Xor_srDeletionEveryRhs : Random3XorSRDeletionEveryRhs := by
  sorry

theorem spareVariables_lowerBound_sr : SpareVariablesLowerBoundSR := by
  sorry

theorem randomRegular3Cnf_inPlaceMulDepthLowerBound : RandomRegular3CnfInPlaceMulDepthLowerBound :=
  by sorry

theorem randomRegular3Cnf_inPlaceMixedLowerBound : RandomRegular3CnfInPlaceMixedLowerBound := by
  sorry

theorem randomRegular3Cnf_projectedLowerBound : RandomRegular3CnfProjectedLowerBound := by
  sorry

theorem affine_krun : AffineKRun := by
  sorry

theorem randomRegular3Cnf_weightedDRATLowerBound : RandomRegular3CnfWeightedDRATLowerBound := by
  sorry

theorem eliminate_spareVariable_strong : EliminateSpareVariableStrong := by
  sorry

theorem barrier : Barrier := by
  sorry

theorem lkSound : LKSound := by
  sorry

theorem erSound : ERSound := by
  sorry

theorem treeResLinSound : TreeResLinSound := by
  sorry

theorem srDoesNotSimulateLK : SRDoesNotSimulateLK := by
  sorry

theorem sprNotPolyOn3Xor : SPRNotPolyOn3Xor := by
  sorry

theorem fregeRulesSound : FregeRulesSound := by
  sorry

theorem fregeImplicationallyComplete : FregeImplicationallyComplete := by
  sorry

theorem fregeSound : FregeSound := by
  sorry

theorem fregeSimulatesLK : FregeSimulatesLK := by
  sorry

theorem random3Xor_fregeUpperBound : Random3XorFregeUpperBound := by
  sorry

theorem srDoesNotSimulateFrege : SRDoesNotSimulateFrege := by
  sorry

theorem srDoesNotSimulateLKStrong : SRDoesNotSimulateLKStrong := by
  sorry

theorem srDoesNotSimulateFregeStrong : SRDoesNotSimulateFregeStrong := by
  sorry

theorem noRuleSimulatesLK : NoRuleSimulatesLK := by
  sorry

theorem noRuleSimulatesFrege : NoRuleSimulatesFrege := by
  sorry

theorem eliminationBlowup_closedForm : EliminationBlowupClosedForm := by
  sorry

end Redundancy
