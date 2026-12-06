import HaysLedger.Arith
import HaysLedger.Ledger

/-
The trial balance.

If every entry balances, the trial balance is zero, for any finite journal.
Posting one more balanced entry keeps a zero trial balance, and keeps the
journal balanced entry by entry. A zero trial balance does not run the other
way: two slips can cancel.
-/

namespace HaysLedger

theorem totalDebits_append :
    ∀ L M : Ledger, totalDebits (L ++ M) = totalDebits L + totalDebits M
  | [], _ => (Nat.zero_add _).symm
  | e :: es, M => by
      show sumLegs e.debits + totalDebits (es ++ M) =
        (sumLegs e.debits + totalDebits es) + totalDebits M
      rw [totalDebits_append es M]
      exact (Nat.add_assoc _ _ _).symm

theorem totalCredits_append :
    ∀ L M : Ledger, totalCredits (L ++ M) = totalCredits L + totalCredits M
  | [], _ => (Nat.zero_add _).symm
  | e :: es, M => by
      show sumLegs e.credits + totalCredits (es ++ M) =
        (sumLegs e.credits + totalCredits es) + totalCredits M
      rw [totalCredits_append es M]
      exact (Nat.add_assoc _ _ _).symm

/-- Balanced entries have equal debit and credit totals. -/
theorem balanced_totals : ∀ L : Ledger, Balanced L → totalDebits L = totalCredits L
  | [], _ => rfl
  | e :: es, h => by
      have he : Entry.balanced e := h e (List.Mem.head es)
      have hes : Balanced es := fun x hx => h x (List.Mem.tail _ hx)
      show sumLegs e.debits + totalDebits es = sumLegs e.credits + totalCredits es
      rw [he, balanced_totals es hes]

/-- A ledger built from balanced entries has trial balance zero.
This is the merchant's check, and it holds for any finite sequence of postings. -/
theorem balanced_ledger_trialBalance (L : Ledger) (h : Balanced L) :
    trialBalance L = 0 := by
  rw [trialBalance, balanced_totals L h]
  exact Arith.natCast_sub_self (totalCredits L)

/-- Posting a balanced entry into a balanced journal leaves every entry balanced. -/
theorem post_preserves_balanced (L : Ledger) (e : Entry)
    (hL : Balanced L) (he : Entry.balanced e) : Balanced (post L e) := by
  intro x hx
  match mem_post hx with
  | Or.inl h => exact hL x h
  | Or.inr h => exact h ▸ he

/-- Posting a balanced entry preserves a zero trial balance.
The journal on the left need not be balanced entry by entry: it is enough
that its trial balance is already zero. -/
theorem post_preserves_trialBalance (L : Ledger) (e : Entry)
    (hL : trialBalance L = 0) (he : Entry.balanced e) :
    trialBalance (post L e) = 0 := by
  have htotals : totalDebits L = totalCredits L := Arith.natCast_sub_eq_zero hL
  rw [trialBalance, post, totalDebits_append, totalCredits_append]
  show ((totalDebits L + totalDebits [e] : Nat) : Int) -
      ((totalCredits L + totalCredits [e] : Nat) : Int) = 0
  have hside : totalDebits [e] = totalCredits [e] := by
    show sumLegs e.debits + 0 = sumLegs e.credits + 0
    rw [he]
  rw [htotals, hside]
  exact Arith.natCast_sub_self _

/-- A slip that debits inventory five cents and credits accounts payable three. -/
def slipHigh : Entry where
  debits := [⟨.inventory, 5⟩]
  credits := [⟨.accountsPayable, 3⟩]

/-- The compensating slip: debit inventory three, credit accounts payable five. -/
def slipLow : Entry where
  debits := [⟨.inventory, 3⟩]
  credits := [⟨.accountsPayable, 5⟩]

private theorem five_ne_three : (5 : Nat) ≠ 3 := by decide

private theorem three_ne_five : (3 : Nat) ≠ 5 :=
  fun h => five_ne_three h.symm

theorem slipHigh_unbalanced : ¬ slipHigh.balanced := by
  intro h
  rw [slipHigh] at h
  change (5 + 0 = 3 + 0) at h
  rw [Arith.add_zero, Arith.add_zero] at h
  exact five_ne_three h

theorem slipLow_unbalanced : ¬ slipLow.balanced := by
  intro h
  rw [slipLow] at h
  change (3 + 0 = 5 + 0) at h
  rw [Arith.add_zero, Arith.add_zero] at h
  exact three_ne_five h

/-- Two unbalanced entries can cancel. The trial balance is zero, and neither
entry balances. Consistency of the totals is not balance of each posting. -/
theorem compensating_errors :
    trialBalance [slipHigh, slipLow] = 0 ∧ ¬ slipHigh.balanced ∧ ¬ slipLow.balanced := by
  refine ⟨?_, slipHigh_unbalanced, slipLow_unbalanced⟩
  have htot : totalDebits [slipHigh, slipLow] = totalCredits [slipHigh, slipLow] := by
    show (5 + 0) + ((3 + 0) + 0) = (3 + 0) + ((5 + 0) + 0)
    -- Dropping `+ 0` leaves `5 + 3 = 3 + 5`, and both numerals compute to 8.
    rw [Arith.add_zero, Arith.add_zero, Arith.add_zero,
        Arith.add_zero, Arith.add_zero, Arith.add_zero]
  rw [trialBalance, htot]
  exact Arith.natCast_sub_self _

#guard trialBalance [slipHigh, slipLow] == 0
#guard totalDebits [slipHigh, slipLow] == 8
#guard totalCredits [slipHigh, slipLow] == 8

end HaysLedger
