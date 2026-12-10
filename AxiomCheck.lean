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
