import VatomMath.Spec
import VatomMath.Bridge
-- What each theorem about the extracted code rests on. Anything beyond Lean's standard
-- `propext`, `Classical.choice` and `Quot.sound` (in particular `sorryAx`) is a gap.
#print axioms vatom.math.mul_spec
#print axioms vatom.math.mul_div_total
#print axioms vatom.math.mul_div_route_a_live
#print axioms vatom.math.sum_loop_spec
#print axioms vatom.math.effective_spec
#print axioms vatom.math.unvested_spec
#print axioms vatom.math.mint_spec
#print axioms vatom.math.redeem_due_spec
#print axioms vatom.math.ratio_spec
#print axioms vatom.math.pay_spec
#print axioms vatom.math.pay_live
#print axioms vatom.math.reconcile_spec
#print axioms vatom.math.process_split_spec
#print axioms vatom.math.join_units_spec
#print axioms vatom.math.claim_payout_spec
#print axioms vatom.math.split_spec
#print axioms vatom.math.split_live
#print axioms vatom.math.allocate_amounts_spec
#print axioms vatom.math.allocate_amounts_live
#print axioms vatom.math.payout_matches_model
#print axioms vatom.math.claim_payout_is_a_claims_step
#print axioms vatom.math.mint_matches_model
#print axioms vatom.math.reconcile_matches_model
