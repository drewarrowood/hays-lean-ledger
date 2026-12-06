# Moses Michael Hays: a double-entry ledger in Lean

A finite ledger of balanced double entries always has trial balance zero, and posting another balanced entry keeps that balance.

The certificate does not show that any entry is true: Lean checks steps, not definitions, premises or data, so the proof can't tell a forged invoice from a true one.

## House likeness

This is a house likeness project. It is fail-able and takes errata.

It is a likeness of a point Moses Michael Hays (1739–1805), Boston merchant, insurer and banker, made in a house discussion about computer-checked proofs. A trial balance is the merchant's computer-checked proof. It shows the books are consistent, but not that any entry is true. A forged invoice posted on both sides balances perfectly.

## The books and the world

An entry is a list of debit legs and a list of credit legs. A leg names an account and a number of cents. The entry is balanced when the two sides total the same. A ledger is a finite list of entries. The trial balance is total debits minus total credits.

If every entry balances, that difference is zero, for any finite journal. Posting one more balanced entry keeps the journal balanced entry by entry, and keeps a zero trial balance. The second fact needs only that the trial balance was already zero. Two slips can cancel: debit inventory 5 and credit accounts payable 3, then the other way around. Neither entry balances, and the trial balance is zero.

The world is a separate list of events. The only event here is goods received on credit, which adds the same number of cents to the goods actually on hand and to the debt actually incurred. The books match the world when book inventory equals those goods and book payables equal that debt.

The posting for a real delivery is debit inventory, credit accounts payable. The same ink is a forgery when the goods never came. Against a world in which nothing was delivered, that one entry still balances, and the book inventory is not the actual inventory. The same extra invoice can be posted on top of the true journal of any world: the books stay balanced, and the inventory is high by the forged amount.

So there is a balanced ledger that does not match the world. Nothing of the form "balanced implies true" holds.

The books do match the world under an extra premise: the journal is exactly the world's own events, each posted as the entry that event justifies. That premise is what makes the books true. Balance follows from it, and the match is not proved from the trial balance. The forged journal is balanced and is not the journal of the silent world, so balance does not supply the premise. The checker never does. The forged entry and the true entry are the same definition.

There is no Mathlib. The development is plain Lean 4.

## Theorems

| Theorem | What it says |
| --- | --- |
| `balanced_ledger_trialBalance` | Balanced entries give trial balance zero. |
| `post_preserves_balanced` | Posting a balanced entry keeps every entry balanced. |
| `post_preserves_trialBalance` | Posting a balanced entry keeps a zero trial balance. |
| `compensating_errors` | Two unbalanced slips can still trial-balance to zero. |
| `forgedInvoice_balanced` | Debit inventory, credit accounts payable, for any amount, balances. |
| `forged_balances_but_untrue` | That journal balances, and its inventory is not the silent world's. |
| `exists_balanced_untrue` | Some balanced ledger does not match its world. |
| `balance_does_not_imply_truth` | "Balanced implies true" does not hold. |
| `balanced_forgery_on_any_world` | One forged invoice spoils any world and still balances. |
| `truth_lives_in_the_premise` | The journal of the world's own events matches that world. |
| `backed_implies_match` | The backing premise, not the trial balance, gives the match. |
| `balance_does_not_supply_the_premise` | A balanced journal need not be the journal of the world. |

The names are in the `HaysLedger` namespace. Supporting lemmas live in `HaysLedger/Ledger.lean`, `HaysLedger/TrialBalance.lean`, `HaysLedger/World.lean`, and `HaysLedger/Arith.lean`.

## How to build

The toolchain is Lean `v4.36.0`, pinned in `lean-toolchain`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake build
```

`lake build` checks the proofs and the `#guard` examples (a 40-cent forgery trials to 0 while book inventory is 40, and the compensating slips trial to 0). It also checks the axiom text below.

Continuous integration is `.github/workflows/ci.yml`. It runs `lake build` with [`leanprover/lean-action@v1.7.1`](https://github.com/leanprover/lean-action), which installs the toolchain from `lean-toolchain` via elan. The job also rejects `sorry`.

## Axioms

`#print axioms` in `HaysLedger/Axioms.lean` reports that each theorem depends on no axioms. `lake build` locks that text with `#guard_msgs`. The same output is in `AXIOMS.md`.

```
'HaysLedger.balanced_totals' does not depend on any axioms
'HaysLedger.balanced_ledger_trialBalance' does not depend on any axioms
'HaysLedger.post_preserves_balanced' does not depend on any axioms
'HaysLedger.post_preserves_trialBalance' does not depend on any axioms
'HaysLedger.slipHigh_unbalanced' does not depend on any axioms
'HaysLedger.slipLow_unbalanced' does not depend on any axioms
'HaysLedger.compensating_errors' does not depend on any axioms
'HaysLedger.forgedInvoice_balanced' does not depend on any axioms
'HaysLedger.forged_still_balances' does not depend on any axioms
'HaysLedger.bookInventory_forged' does not depend on any axioms
'HaysLedger.bookPayables_forged' does not depend on any axioms
'HaysLedger.forged_inventory_disagrees' does not depend on any axioms
'HaysLedger.forged_disagrees' does not depend on any axioms
'HaysLedger.forged_balances_but_untrue' does not depend on any axioms
'HaysLedger.exists_balanced_untrue' does not depend on any axioms
'HaysLedger.balance_does_not_imply_truth' does not depend on any axioms
'HaysLedger.accounts_of_events' does not depend on any axioms
'HaysLedger.map_entry_balanced' does not depend on any axioms
'HaysLedger.ledgerOf_balanced' does not depend on any axioms
'HaysLedger.backed_implies_match' does not depend on any axioms
'HaysLedger.truth_lives_in_the_premise' does not depend on any axioms
'HaysLedger.balance_does_not_supply_the_premise' does not depend on any axioms
'HaysLedger.balanced_forgery_on_any_world' does not depend on any axioms
'HaysLedger.Arith.add_zero' does not depend on any axioms
'HaysLedger.Arith.ofNat_inj' does not depend on any axioms
'HaysLedger.Arith.natCast_sub_zero' does not depend on any axioms
'HaysLedger.Arith.subNatNat_eq_zero' does not depend on any axioms
'HaysLedger.Arith.natCast_sub_eq_subNatNat' does not depend on any axioms
'HaysLedger.Arith.natCast_sub_self' does not depend on any axioms
'HaysLedger.Arith.natCast_sub_eq_zero' does not depend on any axioms
'HaysLedger.Arith.add_ne_self_right' does not depend on any axioms
'HaysLedger.Arith.natCast_add_ne' does not depend on any axioms
```

A plain HTML copy of this page is in [`docs/index.html`](docs/index.html), for GitHub Pages from the `docs` folder on `main`.
