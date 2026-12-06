import HaysLedger.TrialBalance
import HaysLedger.World

/-
`#print axioms` for the theorems in this development.

`#guard_msgs` locks the text, so `lake build` fails if a theorem starts to
depend on an axiom. The same text is recorded in `AXIOMS.md`.
-/

namespace HaysLedger

/-- info: 'HaysLedger.balanced_totals' does not depend on any axioms -/
#guard_msgs in
#print axioms balanced_totals

/-- info: 'HaysLedger.balanced_ledger_trialBalance' does not depend on any axioms -/
#guard_msgs in
#print axioms balanced_ledger_trialBalance

/-- info: 'HaysLedger.post_preserves_balanced' does not depend on any axioms -/
#guard_msgs in
#print axioms post_preserves_balanced

/-- info: 'HaysLedger.post_preserves_trialBalance' does not depend on any axioms -/
#guard_msgs in
#print axioms post_preserves_trialBalance

/-- info: 'HaysLedger.slipHigh_unbalanced' does not depend on any axioms -/
#guard_msgs in
#print axioms slipHigh_unbalanced

/-- info: 'HaysLedger.slipLow_unbalanced' does not depend on any axioms -/
#guard_msgs in
#print axioms slipLow_unbalanced

/-- info: 'HaysLedger.compensating_errors' does not depend on any axioms -/
#guard_msgs in
#print axioms compensating_errors

/-- info: 'HaysLedger.forgedInvoice_balanced' does not depend on any axioms -/
#guard_msgs in
#print axioms forgedInvoice_balanced

/-- info: 'HaysLedger.forged_still_balances' does not depend on any axioms -/
#guard_msgs in
#print axioms forged_still_balances

/-- info: 'HaysLedger.bookInventory_forged' does not depend on any axioms -/
#guard_msgs in
#print axioms bookInventory_forged

/-- info: 'HaysLedger.bookPayables_forged' does not depend on any axioms -/
#guard_msgs in
#print axioms bookPayables_forged

/-- info: 'HaysLedger.forged_inventory_disagrees' does not depend on any axioms -/
#guard_msgs in
#print axioms forged_inventory_disagrees

/-- info: 'HaysLedger.forged_disagrees' does not depend on any axioms -/
#guard_msgs in
#print axioms forged_disagrees

/-- info: 'HaysLedger.forged_balances_but_untrue' does not depend on any axioms -/
#guard_msgs in
#print axioms forged_balances_but_untrue

/-- info: 'HaysLedger.exists_balanced_untrue' does not depend on any axioms -/
#guard_msgs in
#print axioms exists_balanced_untrue

/-- info: 'HaysLedger.balance_does_not_imply_truth' does not depend on any axioms -/
#guard_msgs in
#print axioms balance_does_not_imply_truth

/-- info: 'HaysLedger.accounts_of_events' does not depend on any axioms -/
#guard_msgs in
#print axioms accounts_of_events

/-- info: 'HaysLedger.map_entry_balanced' does not depend on any axioms -/
#guard_msgs in
#print axioms map_entry_balanced

/-- info: 'HaysLedger.ledgerOf_balanced' does not depend on any axioms -/
#guard_msgs in
#print axioms ledgerOf_balanced

/-- info: 'HaysLedger.backed_implies_match' does not depend on any axioms -/
#guard_msgs in
#print axioms backed_implies_match

/-- info: 'HaysLedger.truth_lives_in_the_premise' does not depend on any axioms -/
#guard_msgs in
#print axioms truth_lives_in_the_premise

/-- info: 'HaysLedger.balance_does_not_supply_the_premise' does not depend on any axioms -/
#guard_msgs in
#print axioms balance_does_not_supply_the_premise

/-- info: 'HaysLedger.balanced_forgery_on_any_world' does not depend on any axioms -/
#guard_msgs in
#print axioms balanced_forgery_on_any_world

/-- info: 'HaysLedger.Arith.add_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.add_zero

/-- info: 'HaysLedger.Arith.ofNat_inj' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.ofNat_inj

/-- info: 'HaysLedger.Arith.natCast_sub_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.natCast_sub_zero

/-- info: 'HaysLedger.Arith.subNatNat_eq_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.subNatNat_eq_zero

/-- info: 'HaysLedger.Arith.natCast_sub_eq_subNatNat' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.natCast_sub_eq_subNatNat

/-- info: 'HaysLedger.Arith.natCast_sub_self' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.natCast_sub_self

/-- info: 'HaysLedger.Arith.natCast_sub_eq_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.natCast_sub_eq_zero

/-- info: 'HaysLedger.Arith.add_ne_self_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.add_ne_self_right

/-- info: 'HaysLedger.Arith.natCast_add_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Arith.natCast_add_ne

end HaysLedger
