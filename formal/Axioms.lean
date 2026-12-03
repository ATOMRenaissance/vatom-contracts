import Vatom
-- `lake env lean Axioms.lean` lists what each headline proof rests on. Anything beyond Lean's
-- standard `propext`, `Classical.choice` and `Quot.sound` (in particular `sorryAx`) is a gap.
#print axioms Vatom.run_rate
#print axioms Vatom.run_locked
#print axioms Vatom.stake_never_overpays
#print axioms Vatom.redeem_never_overpays
#print axioms Vatom.Slash.balances
#print axioms Vatom.Slash.pooled_le
#print axioms Vatom.Slash.backing_le
#print axioms Vatom.Slash.pool_share
#print axioms Vatom.Slash.batch_share
#print axioms Vatom.Payout.pay_le_share
#print axioms Vatom.Payout.sumPay_le
#print axioms Vatom.Payout.claims_total
#print axioms Vatom.Payout.every_claim_gets_its_share
#print axioms Vatom.Split.split_bounded
#print axioms Vatom.Split.split_sum
#print axioms Vatom.Allocate.allocate_exact
#print axioms Vatom.Cadence.window_covers
#print axioms Vatom.Cadence.never_eight
#print axioms Vatom.Solvency.run_solvent
#print axioms Vatom.Solvency.claim_covered
#print axioms Vatom.Contract.conservation
#print axioms Vatom.Contract.solvency
#print axioms Vatom.Contract.books_cover
#print axioms Vatom.Contract.books_exact_after
