import SeparableBounds.Randomization
import SeparableBounds.Theorem2
import SeparableBounds.Setting2.Frechet
import SeparableBounds.Result1
import SeparableBounds.Setting2.Result3Sharpness
import SeparableBounds.Relations
import SeparableBounds.Indirect
import SeparableBounds.Setting2.Indirect
import SeparableBounds.Setting2.Sep2KNeeded
import SeparableBounds.Identification
import SeparableBounds.Setting2.Identification
import SeparableBounds.Setting2.Theorem3
import SeparableBounds.Setting2.PathEffects.ThroughL
import SeparableBounds.Setting2.PathEffects.ThroughM
import SeparableBounds.Setting2.PathEffects.ThroughBoth

/-!
# Smoke test

Prints the axiom dependencies of the main theorems.  All of them should depend
only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of
Lean's logic; in particular none depends on `sorryAx`.
-/

namespace SeparableBounds

-- Theorem 1, the three randomization tiers
#print axioms thm1_isLeast
#print axioms thm1_isGreatest
#print axioms thm1_sw_isLeast
#print axioms thm1_sw_isGreatest
#print axioms thm1_tot_isLeast
#print axioms thm1_tot_isGreatest
#print axioms cw_isLeast
#print axioms cw_isGreatest

-- Result 2 and Theorem 2
#print axioms res2_isLeast
#print axioms res2_isGreatest
#print axioms res2_sw_isLeast
#print axioms res2_sw_isGreatest
#print axioms thm2_tot_isLeast
#print axioms thm2_tot_isGreatest
#print axioms thm2_sw_isLeast
#print axioms thm2_sw_isGreatest

-- The Fréchet results: Results 1, 3, 4
#print axioms res1_isLeast
#print axioms res1_isGreatest
#print axioms res1_tot_isLeast
#print axioms res1_sw_isGreatest
#print axioms Setting2.res4_isLeast
#print axioms Setting2.res4_isGreatest
#print axioms Setting2.res4_tot_isLeast
#print axioms Setting2.res4_sw_isGreatest
#print axioms Setting2.res3_mem
#print axioms Setting2.res3_tot_mem
#print axioms Setting2.res3_sw_mem
#print axioms Setting2.res3_not_sharp
#print axioms Setting2.res3_not_isGreatest
#print axioms Setting2.res3_tot_not_sharp
#print axioms Setting2.res3_sw_not_sharp

-- Relations between the bounds (Section `sec:I_relation`)
#print axioms rr_within_sj
#print axioms Setting2.seq_within_gab

-- Theorem 3, Result 5, Theorem 4
#print axioms Setting2.card_RT2
#print axioms Setting2.nde2_sw_values_eq
#print axioms Setting2.nde2_tot_values_eq
#print axioms Setting2.sde2_values_eq
#print axioms Setting2.sde2_sw_values_eq
#print axioms Setting2.sde2_pop_mem
#print axioms Setting2.nde2_diag_mem
#print axioms exists_plan
#print axioms Setting2.sdeLB2_attained
#print axioms Setting2.sdeUB2_attained
#print axioms Setting2.thm3_diag_isLeast
#print axioms Setting2.thm3_diag_isGreatest
#print axioms Setting2.thm3_diag_tot_isLeast
#print axioms Setting2.thm3_diag_tot_isGreatest
#print axioms Setting2.thm3_diag_sw_isLeast
#print axioms Setting2.thm3_diag_sw_isGreatest
#print axioms Setting2.res5_isLeast
#print axioms Setting2.res5_isGreatest
#print axioms Setting2.thm4_tot_isLeast
#print axioms Setting2.thm4_tot_isGreatest
#print axioms Setting2.thm4_sw_isLeast
#print axioms Setting2.thm4_sw_isGreatest
#print axioms Setting2.thm4_joint_isLeast
#print axioms Setting2.thm4_joint_isGreatest

#print axioms Setting2.gabLB2_eq
#print axioms Setting2.gabUB2_eq
#print axioms Setting2.thm3_diag_isLeast_gab
#print axioms Setting2.thm3_diag_isGreatest_gab
#print axioms Setting2.thm3_diag_tot_isLeast_gab
#print axioms Setting2.thm3_diag_tot_isGreatest_gab
#print axioms Setting2.res5_isLeast_gab
#print axioms Setting2.res5_isGreatest_gab
#print axioms Setting2.thm4_tot_isLeast_gab
#print axioms Setting2.thm4_tot_isGreatest_gab
#print axioms Setting2.thm4_sw_isLeast_gab
#print axioms Setting2.thm4_sw_isGreatest_gab
#print axioms Setting2.thm3_diag_sw_isLeast_gab
#print axioms Setting2.thm3_diag_sw_isGreatest_gab
#print axioms Setting2.thm4_joint_isLeast_gab
#print axioms Setting2.thm4_joint_isGreatest_gab
#print axioms nie_isLeast
#print axioms nie_isGreatest
#print axioms nie_tot_isLeast
#print axioms nie_tot_isGreatest
#print axioms nie_sw_isLeast
#print axioms nie_sw_isGreatest
#print axioms sie_joint_isLeast
#print axioms sie_joint_isGreatest
#print axioms sie_sw_isLeast
#print axioms sie_sw_isGreatest
#print axioms sie_pop_isLeast
#print axioms sie_pop_isGreatest
#print axioms sie_totPop_isLeast
#print axioms sie_totPop_isGreatest
#print axioms sie_swPop_isLeast
#print axioms sie_swPop_isGreatest
#print axioms nde_add_nie
#print axioms nde_add_nie'
#print axioms sde_add_sie
#print axioms sde_add_sie'
#print axioms nieLBprint_eq
#print axioms nieUBprint_eq
#print axioms Setting2.cw2_isLeast
#print axioms Setting2.cw2_isGreatest
#print axioms Setting2.nie2_isLeast
#print axioms Setting2.nie2_isGreatest
#print axioms Setting2.nie2_tot_isLeast
#print axioms Setting2.nie2_tot_isGreatest
#print axioms Setting2.nie2_sw_isLeast
#print axioms Setting2.nie2_sw_isGreatest
#print axioms Setting2.sie2_joint_isLeast
#print axioms Setting2.sie2_joint_isGreatest
#print axioms Setting2.sie2_sw_isLeast
#print axioms Setting2.sie2_sw_isGreatest
#print axioms Setting2.sie2_pop_isLeast
#print axioms Setting2.sie2_pop_isGreatest
#print axioms Setting2.sie2_totPop_isLeast
#print axioms Setting2.sie2_totPop_isGreatest
#print axioms Setting2.sie2_swPop_isLeast
#print axioms Setting2.sie2_swPop_isGreatest
#print axioms Setting2.nde2_add_nie2
#print axioms Setting2.nde2_add_nie2'
#print axioms Setting2.sde2_add_sie2
#print axioms Setting2.sde2_add_sie2'
#print axioms Setting2.sieLB2print_eq
#print axioms Setting2.sieUB2print_eq
#print axioms Setting2.sep2_Qce
#print axioms Setting2.not_sep2K_Qce
#print axioms Setting2.sde2_Qce
#print axioms Setting2.gabLB2_pce
#print axioms Setting2.thm4_needs_sep2K
#print axioms Setting2.sep2_isLeast_pce
#print axioms Setting2.thm4_sw_needs_sep2K
#print axioms Setting2.thm4_tot_needs_sep2K

#print axioms cw_identified
#print axioms nde_identified
#print axioms nde_identified_tot
#print axioms nde_identified_sw
#print axioms xcw_factor
#print axioms xcw_identified
#print axioms sde_identified
#print axioms sde_identified_IL
#print axioms sde_identified_tot
#print axioms sde_identified_sw
#print axioms cwi_of_ILsep1
#print axioms sde_zero_of_no_direct
#print axioms sep1_swisep_not_cwi
#print axioms sde_ne_nde_Qb
#print axioms sepPop_Qc
#print axioms not_separable_Tc
#print axioms not_swisep_Qc
#print axioms sde_Qc
#print axioms nde_Qc
#print axioms Setting2.crossT2_identified
#print axioms Setting2.nde2_identified
#print axioms Setting2.nde2_identified_tot
#print axioms Setting2.nde2_identified_sw
#print axioms Setting2.xT2_factor
#print axioms Setting2.xT2_identified
#print axioms Setting2.sde2_identified
#print axioms Setting2.sde2_identified_IL
#print axioms Setting2.sde2_identified_tot
#print axioms Setting2.sde2_identified_sw
#print axioms Setting2.sep2K_of_cw2

-- Theorem 3 and Result 5 for every index
#print axioms exists_coupling
#print axioms Setting2.transport_isLeast
#print axioms Setting2.Cert.complete
#print axioms Setting2.thm3_isLeast
#print axioms Setting2.thm3_isGreatest
#print axioms Setting2.thm3_sw_isLeast
#print axioms Setting2.thm3_sw_isGreatest
#print axioms Setting2.thm3_tot_isLeast
#print axioms Setting2.thm3_tot_isGreatest
#print axioms Setting2.res5_all_isLeast
#print axioms Setting2.res5_all_isGreatest
#print axioms Setting2.res5_all_sw_isLeast
#print axioms Setting2.res5_all_sw_isGreatest

-- The path-specific indirect effects
#print axioms Setting2.nie2_eq_paths
#print axioms Setting2.nieL_isLeast
#print axioms Setting2.nieL_isGreatest
#print axioms Setting2.nieL_sw_isLeast
#print axioms Setting2.nieL_sw_isGreatest
#print axioms Setting2.nieL_tot_isLeast
#print axioms Setting2.nieL_tot_isGreatest
#print axioms Setting2.nieM_isLeast
#print axioms Setting2.nieM_isGreatest
#print axioms Setting2.nieM_sw_isLeast
#print axioms Setting2.nieM_sw_isGreatest
#print axioms Setting2.nieM_tot_isLeast
#print axioms Setting2.nieM_tot_isGreatest
#print axioms Setting2.nieLM_isLeast
#print axioms Setting2.nieLM_isGreatest
#print axioms Setting2.nieLM_sw_isLeast
#print axioms Setting2.nieLM_sw_isGreatest
#print axioms Setting2.nieLM_tot_isLeast
#print axioms Setting2.nieLM_tot_isGreatest

end SeparableBounds
