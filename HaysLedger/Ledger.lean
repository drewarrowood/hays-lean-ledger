import HaysLedger.Arith

/-
A double-entry ledger.

An entry is a list of debit legs and a list of credit legs. Each leg names
an account and an amount in cents. A ledger is a finite list of entries,
the journal in the order it was posted.
-/

namespace HaysLedger

/-- Accounts used in the parable. Cash is on the chart; the story turns on
inventory and accounts payable. -/
inductive Account where
  | cash
  | inventory
  | accountsPayable
  deriving Repr

/-- One side of a posting: an account and a number of cents. -/
structure Leg where
  account : Account
  amount : Nat
  deriving Repr

/-- A journal entry, split into its debit legs and its credit legs. -/
structure Entry where
  debits : List Leg
  credits : List Leg
  deriving Repr

/-- The books: a finite sequence of journal entries. -/
abbrev Ledger := List Entry

/-- Cents on one side of an entry. -/
def sumLegs : List Leg → Nat
  | [] => 0
  | l :: ls => l.amount + sumLegs ls

/-- An entry balances when the debit cents equal the credit cents. -/
def Entry.balanced (e : Entry) : Prop :=
  sumLegs e.debits = sumLegs e.credits

/-- A ledger is balanced when every entry in it is. -/
def Balanced (L : Ledger) : Prop :=
  ∀ e ∈ L, Entry.balanced e

/-- Total debit cents in the journal. -/
def totalDebits : Ledger → Nat
  | [] => 0
  | e :: es => sumLegs e.debits + totalDebits es

/-- Total credit cents in the journal. -/
def totalCredits : Ledger → Nat
  | [] => 0
  | e :: es => sumLegs e.credits + totalCredits es

/-- The trial balance, in cents: total debits minus total credits.
Zero means the books are consistent with each other. -/
def trialBalance (L : Ledger) : Int :=
  (totalDebits L : Int) - (totalCredits L : Int)

/-- Post an entry at the foot of the journal. -/
def post (L : Ledger) (e : Entry) : Ledger :=
  L ++ [e]

/-- Cents a leg contributes to one account: the amount, when the accounts agree. -/
def amountOn (a : Account) (l : Leg) : Nat :=
  -- cash, inventory, accounts payable
  a.casesOn
    (l.account.casesOn l.amount 0 0)
    (l.account.casesOn 0 l.amount 0)
    (l.account.casesOn 0 0 l.amount)

/-- Cents on one side of an entry that land on `a`. -/
def sumOn (a : Account) : List Leg → Nat
  | [] => 0
  | l :: ls => amountOn a l + sumOn a ls

/-- Debit cents posted to `a`. -/
def debitsOn (a : Account) : Ledger → Nat
  | [] => 0
  | e :: es => sumOn a e.debits + debitsOn a es

/-- Credit cents posted to `a`. -/
def creditsOn (a : Account) : Ledger → Nat
  | [] => 0
  | e :: es => sumOn a e.credits + creditsOn a es

/-- Debit balance of an account: debits minus credits. -/
def netDebit (L : Ledger) (a : Account) : Int :=
  (debitsOn a L : Int) - (creditsOn a L : Int)

/-- Credit balance of an account: credits minus debits. -/
def netCredit (L : Ledger) (a : Account) : Int :=
  (creditsOn a L : Int) - (debitsOn a L : Int)

/-- Book inventory, an asset, so a debit balance. -/
def bookInventory (L : Ledger) : Int :=
  netDebit L .inventory

/-- Book accounts payable, a liability, so a credit balance. -/
def bookPayables (L : Ledger) : Int :=
  netCredit L .accountsPayable

theorem sumOn_singleton (a : Account) (l : Leg) : sumOn a [l] = amountOn a l :=
  Arith.add_zero (amountOn a l)

theorem mem_post {x : Entry} {L : Ledger} {e : Entry} (h : x ∈ post L e) :
    x ∈ L ∨ x = e := by
  induction L with
  | nil =>
      match h with
      | .head _ => exact Or.inr rfl
      | .tail _ hm => nomatch hm
  | cons _ zs ih =>
      match h with
      | .head _ => exact Or.inl (List.Mem.head _)
      | .tail _ hm =>
          match ih hm with
          | Or.inl hz => exact Or.inl (List.Mem.tail _ hz)
          | Or.inr hy => exact Or.inr hy

end HaysLedger
