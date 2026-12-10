/- Run with `lake env lean AxiomCheck.lean` after `lake build`.
Every theorem should depend only on `propext`, `Classical.choice` and `Quot.sound`. -/
import SBPParity
open SBPParity
-- Lemma 4.1 (i)
#print axioms row_cond_prob
#print axioms expect_Z
#print axioms condExpect_Z
#print axioms condExpect_Z_eq_mul_Mn
-- Lemma 4.1 (ii)
#print axioms dn_odd
#print axioms dn_even
#print axioms binom_local_limit
#print axioms sqrt_mul_abs_dn_tendsto
#print axioms m_mul_rhon_sq_tendsto
-- Lemma 4.1 (iii) and moments of M_n
#print axioms Mn_eq_cosh
#print axioms Mn_ge
#print axioms tendsto_cn
#print axioms tendsto_an
#print axioms Mn_mean
#print axioms Mn_sq_mean
#print axioms tendsto_Mn_sq_mean
-- Lemma 4.8 and moments of 𝓜_w(N')
#print axioms gaussid_one
#print axioms gaussid_two
#print axioms calM_mean
#print axioms calM_sq_mean
-- Lemma 4.7: exact Walsh–Krawtchouk expansion
#print axioms q2_walsh
#print axioms q2par_walsh
#print axioms secondMoment_eq
#print axioms fk_zero
#print axioms fk_self
#print axioms fk_odd
#print axioms fk_two
#print axioms fk_sub_one
#print axioms fk_sub_two
#print axioms sum_choose_fk_sq
#print axioms kraw_symm
#print axioms kraw_rec
#print axioms kraw_orth
#print axioms kraw_decay
#print axioms kraw_decay_wide
#print axioms alt_sum_one
#print axioms alt_sum_two
#print axioms abs_dn_le
-- Lemma 4.7 (i), (ii) and the wide-range bound
#print axioms pair_expansion
#print axioms pair_parity
#print axioms pair_upper_wide
-- Lemma 3.1: the corrected second moment
#print axioms binom_chernoff
#print axioms binom_local_uniform
#print axioms parity_riemann
#print axioms integral_exp_sq_gauss
#print axioms second_moment_limit
-- Lemma 4.9 and Theorem 2.1 (Gaussian computations)
#print axioms integral_truncExp
#print axioms integral_truncExp_sq_le
#print axioms tail_uniform
#print axioms integral_exp_lognormal
#print axioms integral_even_limit
#print axioms tendsto_L
#print axioms one_sub_mu2kap
#print axioms wK_eq
#print axioms log_calM_not_gaussian
#print axioms even_limit_not_lognormal
-- Theorems 2.2 and 2.3
#print axioms ip_eq_parity
#print axioms probG_Z_pos_le
#print axioms threshold_upper
#print axioms EZ_growth
#print axioms threshold_lower
#print axioms Pstar_eq
#print axioms contiguity_of_UI
#print axioms contiguity
-- Theorem 2.4
#print axioms freezing_gap
#print axioms sum_choose_exp_tendsto
#print axioms Estar_nbrs_eq
#print axioms freezing_planted
#print axioms freezing
-- Theorem 2.5
#print axioms T3_bound
#print axioms convInP_of_secondMoment
#print axioms cyc_mean
#print axioms cyc_orth
#print axioms cyc_sq_le
