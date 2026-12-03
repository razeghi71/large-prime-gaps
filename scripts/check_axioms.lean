/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import LargePrimeGaps

/-!
Prints the axioms on which every theorem listed in `docs/PAPER_MAP.md` depends. Run with

    lake env lean scripts/check_axioms.lean

Every line of the output must read
`'LargePrimeGaps.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`;
`scripts/verify.sh` compares it with `scripts/expected_axioms.txt`.
-/

#print axioms LargePrimeGaps.theorem_1_1
#print axioms LargePrimeGaps.theorem_1_1_paper_constant
#print axioms LargePrimeGaps.corollary_1_2
#print axioms LargePrimeGaps.theoremA
#print axioms LargePrimeGaps.corollary_1_3
#print axioms LargePrimeGaps.proposition_2_3
#print axioms LargePrimeGaps.lemma_3_1
#print axioms LargePrimeGaps.lemma_3_2
#print axioms LargePrimeGaps.superfactorial_mul_dvd_det_interpMatSum
#print axioms LargePrimeGaps.det_interpMat_eq
#print axioms LargePrimeGaps.theorem_3_3
#print axioms LargePrimeGaps.theorem_4_1
#print axioms LargePrimeGaps.powDvdBlock_iff
#print axioms LargePrimeGaps.prime_pow_dvd_choose_iff
#print axioms LargePrimeGaps.primeCounting_le_four_mul_div_log
#print axioms LargePrimeGaps.div_pow_le_choose
#print axioms LargePrimeGaps.log_superfactorial_ge
#print axioms LargePrimeGaps.range1
#print axioms LargePrimeGaps.range2
#print axioms LargePrimeGaps.range3
#print axioms LargePrimeGaps.range4
#print axioms LargePrimeGaps.range12_const
#print axioms LargePrimeGaps.range3_sharp
#print axioms LargePrimeGaps.range4_sharp
#print axioms LargePrimeGaps.range3_asymp
#print axioms LargePrimeGaps.range4_asymp
#print axioms LargePrimeGaps.table_2_5
#print axioms LargePrimeGaps.table_3
#print axioms LargePrimeGaps.table_4
#print axioms LargePrimeGaps.table_6
#print axioms LargePrimeGaps.table_10
#print axioms LargePrimeGaps.table_20
#print axioms LargePrimeGaps.table_30
#print axioms LargePrimeGaps.tableBound_tendsto
#print axioms LargePrimeGaps.rangeIIILimit_bounds
#print axioms LargePrimeGaps.theoremA_hyps_of_ell_ge_23
#print axioms LargePrimeGaps.langevin_range
#print axioms LargePrimeGaps.langevin_gt_148
#print axioms LargePrimeGaps.theoremA_upper
#print axioms LargePrimeGaps.theoremA_upper_switch
#print axioms LargePrimeGaps.rangeIVBound_le_switch
#print axioms LargePrimeGaps.cross_1e4
#print axioms LargePrimeGaps.cross_1e6
#print axioms LargePrimeGaps.cross_1e10
#print axioms LargePrimeGaps.cross_1e20
#print axioms LargePrimeGaps.cross_1e30
#print axioms LargePrimeGaps.rangeIIIBound_tendsto
#print axioms LargePrimeGaps.rangeIVBound_tendsto
#print axioms LargePrimeGaps.optimalSwitchRatio_eq
#print axioms LargePrimeGaps.optimalSwitchRatio_bounds
#print axioms LargePrimeGaps.crossing_near_optimalSwitchRatio
#print axioms LargePrimeGaps.erdosGap_eq_max
#print axioms LargePrimeGaps.bigFactorSeq_zero_eq
#print axioms LargePrimeGaps.erdosGap_113_ge
#print axioms LargePrimeGaps.shoreyGap_113_ge
#print axioms LargePrimeGaps.shoreyGap_113_eq_126
#print axioms LargePrimeGaps.erdosGap_126_eq_shoreyGap
#print axioms LargePrimeGaps.shoreyGap_113_of_table
#print axioms LargePrimeGaps.erdosGap_113_of_table
