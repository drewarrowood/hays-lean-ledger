import HaysLedger.Arith
import HaysLedger.Ledger
import HaysLedger.TrialBalance

/-
The world beside the books.

A world is a list of events that actually happened. The only event in this
parable is goods received on credit: inventory arrives, and an equal debt is
incurred. The books meet the world when book inventory equals the goods
actually received and book payables equal the debt actually incurred.

A forged invoice has the same shape as the entry a real delivery would
justify. The ink balances either way. Only the world can tell them apart.
-/

namespace HaysLedger

/-- Something that happened, whether or not anyone posted it. -/
inductive WorldEvent where
  | goodsReceived (value : Nat)
  deriving Repr

/-- The world: the events that actually happened, in order. -/
structure World where
  events : List WorldEvent
  deriving Repr

/-- Cents of goods actually received. -/
def inventoryOf : List WorldEvent → Nat
  | [] => 0
  | .goodsReceived v :: es => v + inventoryOf es

def World.inventory (w : World) : Nat :=
  inventoryOf w.events

/-- In this model every receipt is on credit, so the real debt equals the
goods received. -/
def World.payables (w : World) : Nat :=
  inventoryOf w.events

/-- A world in which nothing was delivered and nothing is owed. -/
def silentWorld : World where
  events := []

/-- The books agree with the world on inventory and on accounts payable. -/
def booksMatch (L : Ledger) (w : World) : Prop :=
  bookInventory L = (w.inventory : Int) ∧ bookPayables L = (w.payables : Int)

/-- Dr Inventory, Cr Accounts Payable, for `value` cents.
This is what a clerk posts for goods received on credit. It is also what a
clerk posts for goods that never came. The entry does not say which. -/
def forgedInvoice (value : Nat) : Entry where
  debits := [⟨.inventory, value⟩]
  credits := [⟨.accountsPayable, value⟩]

/-- The journal entry a real delivery justifies. It is the same entry as the forgery. -/
def entryOf : WorldEvent → Entry
  | .goodsReceived v => forgedInvoice v

/-- The journal of a world's own events, and nothing else. -/
def ledgerOf (w : World) : Ledger :=
  w.events.map entryOf

/-- Every entry is the posting of an event in this world. -/
def Backed (L : Ledger) (w : World) : Prop :=
  L = ledgerOf w

theorem forgedInvoice_balanced (v : Nat) : (forgedInvoice v).balanced := rfl

theorem forged_ledger_balanced (v : Nat) : Balanced [forgedInvoice v] := by
  intro e he
  cases he with
  | head => exact forgedInvoice_balanced v
  | tail _ hm => nomatch hm

/-- The forged journal is balanced entry by entry, and its trial balance is zero. -/
theorem forged_still_balances (v : Nat) :
    Balanced [forgedInvoice v] ∧ trialBalance [forgedInvoice v] = 0 :=
  ⟨forged_ledger_balanced v, balanced_ledger_trialBalance _ (forged_ledger_balanced v)⟩

private theorem debitsOn_forged_inventory (v : Nat) :
    debitsOn .inventory [forgedInvoice v] = v :=
  (congrArg (fun s => s + 0) (sumOn_singleton .inventory ⟨.inventory, v⟩)).trans (Arith.add_zero v)

private theorem creditsOn_forged_inventory (v : Nat) :
    creditsOn .inventory [forgedInvoice v] = 0 :=
  congrArg (fun s => s + 0) (sumOn_singleton .inventory ⟨.accountsPayable, v⟩)

private theorem creditsOn_forged_payable (v : Nat) :
    creditsOn .accountsPayable [forgedInvoice v] = v :=
  (congrArg (fun s => s + 0) (sumOn_singleton .accountsPayable ⟨.accountsPayable, v⟩)).trans
    (Arith.add_zero v)

private theorem debitsOn_forged_payable (v : Nat) :
    debitsOn .accountsPayable [forgedInvoice v] = 0 :=
  congrArg (fun s => s + 0) (sumOn_singleton .accountsPayable ⟨.inventory, v⟩)

theorem bookInventory_forged (v : Nat) : bookInventory [forgedInvoice v] = (v : Int) := by
  show (debitsOn .inventory [forgedInvoice v] : Int) -
      (creditsOn .inventory [forgedInvoice v] : Int) = (v : Int)
  rw [debitsOn_forged_inventory, creditsOn_forged_inventory]
  exact Arith.natCast_sub_zero v

theorem bookPayables_forged (v : Nat) : bookPayables [forgedInvoice v] = (v : Int) := by
  show (creditsOn .accountsPayable [forgedInvoice v] : Int) -
      (debitsOn .accountsPayable [forgedInvoice v] : Int) = (v : Int)
  rw [creditsOn_forged_payable, debitsOn_forged_payable]
  exact Arith.natCast_sub_zero v

/-- The book inventory is not the goods on hand. Here the goods on hand are none. -/
theorem forged_inventory_disagrees (v : Nat) (hv : v ≠ 0) :
    bookInventory [forgedInvoice v] ≠ (silentWorld.inventory : Int) :=
  fun h => hv (Arith.ofNat_inj ((bookInventory_forged v).symm.trans h))

/-- The forged books do not match the silent world. -/
theorem forged_disagrees (v : Nat) (hv : v ≠ 0) :
    ¬ booksMatch [forgedInvoice v] silentWorld :=
  fun h => forged_inventory_disagrees v hv h.1

/-- Posted against a world with no delivery, the forgery still balances,
and the book inventory still disagrees with the actual inventory. -/
theorem forged_balances_but_untrue (v : Nat) (hv : v ≠ 0) :
    (forgedInvoice v).balanced ∧
      trialBalance [forgedInvoice v] = 0 ∧
        bookInventory [forgedInvoice v] ≠ (silentWorld.inventory : Int) :=
  ⟨forgedInvoice_balanced v, (forged_still_balances v).2, forged_inventory_disagrees v hv⟩

private theorem one_ne_zero : (1 : Nat) ≠ 0 := by
  intro h
  cases h

/-- There is a balanced ledger that does not match the world. -/
theorem exists_balanced_untrue :
    ∃ L : Ledger, ∃ w : World,
      Balanced L ∧ trialBalance L = 0 ∧ ¬ booksMatch L w :=
  Exists.intro [forgedInvoice 1] <|
    Exists.intro silentWorld <|
      And.intro (forged_still_balances 1).1 <|
        And.intro (forged_still_balances 1).2 <|
          forged_disagrees 1 one_ne_zero

/-- No theorem of the form "balanced implies true" can hold.
Balance of the entries, and a zero trial balance, do not imply that the
books agree with the world. -/
theorem balance_does_not_imply_truth :
    ¬ ∀ L : Ledger, ∀ w : World,
        Balanced L → trialBalance L = 0 → booksMatch L w :=
  fun h =>
    exists_balanced_untrue.elim fun L rest =>
      rest.elim fun w hw =>
        hw.2.2 (h L w hw.1 hw.2.1)

private theorem debitsOn_append (a : Account) :
    ∀ L M : Ledger, debitsOn a (L ++ M) = debitsOn a L + debitsOn a M
  | [], _ => (Nat.zero_add _).symm
  | e :: es, M => by
      show sumOn a e.debits + debitsOn a (es ++ M) =
        (sumOn a e.debits + debitsOn a es) + debitsOn a M
      rw [debitsOn_append a es M]
      exact (Nat.add_assoc _ _ _).symm

private theorem creditsOn_append (a : Account) :
    ∀ L M : Ledger, creditsOn a (L ++ M) = creditsOn a L + creditsOn a M
  | [], _ => (Nat.zero_add _).symm
  | e :: es, M => by
      show sumOn a e.credits + creditsOn a (es ++ M) =
        (sumOn a e.credits + creditsOn a es) + creditsOn a M
      rw [creditsOn_append a es M]
      exact (Nat.add_assoc _ _ _).symm

/-- What the accounts say when the journal is exactly the world's events. -/
theorem accounts_of_events :
    ∀ es : List WorldEvent,
      debitsOn .inventory (es.map entryOf) = inventoryOf es ∧
        creditsOn .inventory (es.map entryOf) = 0 ∧
          creditsOn .accountsPayable (es.map entryOf) = inventoryOf es ∧
            debitsOn .accountsPayable (es.map entryOf) = 0
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | .goodsReceived v :: es => by
      have ih := accounts_of_events es
      refine ⟨?_, ?_, ?_, ?_⟩
      · show sumOn .inventory (forgedInvoice v).debits +
            debitsOn .inventory (es.map entryOf) = v + inventoryOf es
        have hdeb : sumOn .inventory (forgedInvoice v).debits = v :=
          sumOn_singleton .inventory ⟨.inventory, v⟩
        rw [hdeb, ih.1]
      · show sumOn .inventory (forgedInvoice v).credits +
            creditsOn .inventory (es.map entryOf) = 0
        have hcred : sumOn .inventory (forgedInvoice v).credits = 0 :=
          sumOn_singleton .inventory ⟨.accountsPayable, v⟩
        rw [hcred, ih.2.1]
      · show sumOn .accountsPayable (forgedInvoice v).credits +
            creditsOn .accountsPayable (es.map entryOf) = v + inventoryOf es
        have hpcred : sumOn .accountsPayable (forgedInvoice v).credits = v :=
          sumOn_singleton .accountsPayable ⟨.accountsPayable, v⟩
        rw [hpcred, ih.2.2.1]
      · show sumOn .accountsPayable (forgedInvoice v).debits +
            debitsOn .accountsPayable (es.map entryOf) = 0
        have hpdeb : sumOn .accountsPayable (forgedInvoice v).debits = 0 :=
          sumOn_singleton .accountsPayable ⟨.inventory, v⟩
        rw [hpdeb, ih.2.2.2]

private theorem bookInventory_of_counts {L : Ledger} {n : Nat}
    (hd : debitsOn .inventory L = n) (hc : creditsOn .inventory L = 0) :
    bookInventory L = (n : Int) := by
  show (debitsOn .inventory L : Int) - (creditsOn .inventory L : Int) = (n : Int)
  rw [hd, hc]
  exact Arith.natCast_sub_zero n

private theorem bookPayables_of_counts {L : Ledger} {n : Nat}
    (hc : creditsOn .accountsPayable L = n) (hd : debitsOn .accountsPayable L = 0) :
    bookPayables L = (n : Int) := by
  show (creditsOn .accountsPayable L : Int) - (debitsOn .accountsPayable L : Int) = (n : Int)
  rw [hc, hd]
  exact Arith.natCast_sub_zero n

theorem map_entry_balanced (es : List WorldEvent) : Balanced (es.map entryOf) := by
  intro e he
  induction es with
  | nil => nomatch he
  | cons ev rest ih =>
      cases ev with
      | goodsReceived v =>
          cases he with
          | head => exact forgedInvoice_balanced v
          | tail _ ht => exact ih ht

theorem ledgerOf_balanced (w : World) : Balanced (ledgerOf w) :=
  map_entry_balanced w.events

/-- If every entry is backed by an event of this world, the books match the world.
The trial balance is not an assumption. The backing is the whole premise. -/
theorem backed_implies_match (L : Ledger) (w : World) (h : Backed L w) :
    booksMatch L w := by
  rw [h]
  have acc := accounts_of_events w.events
  refine ⟨?_, ?_⟩
  · exact bookInventory_of_counts acc.1 acc.2.1
  · have hpay : w.payables = inventoryOf w.events := rfl
    rw [hpay]
    exact bookPayables_of_counts acc.2.2.1 acc.2.2.2

/-- Balance follows from the backing too, but the match does not use it.
Truth lives in the premise that each entry is a real event, not in the checker. -/
theorem truth_lives_in_the_premise (w : World) :
    Balanced (ledgerOf w) ∧ booksMatch (ledgerOf w) w :=
  ⟨ledgerOf_balanced w, backed_implies_match _ w rfl⟩

/-- Balance does not supply that premise. The forgery is a balanced journal
that is not the journal of the silent world. -/
theorem balance_does_not_supply_the_premise :
    ∃ L : Ledger, ∃ w : World,
      Balanced L ∧ trialBalance L = 0 ∧ ¬ Backed L w :=
  ⟨[forgedInvoice 1], silentWorld,
    (forged_still_balances 1).1,
    (forged_still_balances 1).2,
    fun h => by
      unfold Backed ledgerOf at h
      have hs : silentWorld.events = [] := rfl
      rw [hs] at h
      exact List.cons_ne_nil (forgedInvoice 1) [] h⟩

private theorem sub_cast_zero (n : Nat) : (n : Int) - ((0 : Nat) : Int) = (n : Int) :=
  Arith.natCast_sub_zero n

private theorem bookInventory_post_forged (L : Ledger) (v : Nat) :
    bookInventory (post L (forgedInvoice v)) =
      ((debitsOn .inventory L + v : Nat) : Int) - (creditsOn .inventory L : Int) := by
  show (debitsOn .inventory (L ++ [forgedInvoice v]) : Int) -
      (creditsOn .inventory (L ++ [forgedInvoice v]) : Int) = _
  rw [debitsOn_append, creditsOn_append, debitsOn_forged_inventory, creditsOn_forged_inventory,
    Arith.add_zero]

/-- For any world, one more forged invoice keeps the books balanced and
makes the book inventory disagree with the goods actually received. -/
theorem balanced_forgery_on_any_world (w : World) (v : Nat) (hv : v ≠ 0) :
    Balanced (post (ledgerOf w) (forgedInvoice v)) ∧
      trialBalance (post (ledgerOf w) (forgedInvoice v)) = 0 ∧
        bookInventory (post (ledgerOf w) (forgedInvoice v)) ≠ (w.inventory : Int) := by
  have htrue := truth_lives_in_the_premise w
  refine ⟨?_, ?_, ?_⟩
  · exact post_preserves_balanced _ _ htrue.1 (forgedInvoice_balanced v)
  · exact post_preserves_trialBalance _ _ (balanced_ledger_trialBalance _ htrue.1)
      (forgedInvoice_balanced v)
  · have acc := accounts_of_events w.events
    rw [bookInventory_post_forged, ledgerOf, acc.1, acc.2.1, sub_cast_zero]
    exact Arith.natCast_add_ne hv

#guard trialBalance [forgedInvoice 40] == 0
#guard bookInventory [forgedInvoice 40] == (40 : Int)
#guard bookPayables [forgedInvoice 40] == (40 : Int)
#guard silentWorld.inventory == 0
#guard bookInventory [forgedInvoice 40] != (silentWorld.inventory : Int)

end HaysLedger
