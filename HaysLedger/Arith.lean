/-
Arithmetic for the trial balance.

Amounts on the books are natural numbers of cents. The trial balance is
their difference as an integer. These lemmas are proved from the inductive
definitions of `Nat` and `Int`, so the accounting theorems can stay free of
extra axioms.
-/

namespace HaysLedger.Arith

theorem add_zero (n : Nat) : n + 0 = n := by
  rw [Nat.add_comm, Nat.zero_add]

theorem ofNat_inj {m n : Nat} (h : (m : Int) = (n : Int)) : m = n := by
  cases h
  rfl

/-- `(n : Int) - 0` is `n`, including the `+ 0` that `Int` subtraction inserts. -/
theorem natCast_sub_zero (n : Nat) : (n : Int) - 0 = n := by
  show Int.ofNat (n + 0) = Int.ofNat n
  exact congrArg Int.ofNat (add_zero n)

theorem subNatNat_of_zero (m n : Nat) (h : n - m = 0) :
    Int.subNatNat m n = Int.ofNat (m - n) := by
  rw [Int.subNatNat, h]

theorem subNatNat_of_succ (m n k : Nat) (h : n - m = k + 1) :
    Int.subNatNat m n = Int.negSucc k := by
  rw [Int.subNatNat, h]

private theorem sub_zero_rfl (n : Nat) : n - 0 = n := rfl

private theorem eq_of_both_sub_zero {m n : Nat} (h1 : m - n = 0) (h2 : n - m = 0) : m = n := by
  induction m generalizing n with
  | zero =>
      rw [sub_zero_rfl] at h2
      exact h2.symm
  | succ m ih =>
      cases n with
      | zero =>
          rw [sub_zero_rfl] at h1
          cases h1
      | succ n =>
          apply congrArg Nat.succ
          apply ih
          · rw [Nat.succ_sub_succ] at h1
            exact h1
          · rw [Nat.succ_sub_succ] at h2
            exact h2

/-- `subNatNat m n = 0` only when the two naturals are the same. -/
theorem subNatNat_eq_zero {m n : Nat} (h : Int.subNatNat m n = 0) : m = n := by
  match hsub : n - m with
  | 0 =>
      have hform : Int.subNatNat m n = Int.ofNat (m - n) := subNatNat_of_zero m n hsub
      have h0 : m - n = 0 := ofNat_inj (hform.symm.trans h)
      exact eq_of_both_sub_zero h0 hsub
  | k + 1 =>
      have hform : Int.subNatNat m n = Int.negSucc k := subNatNat_of_succ m n k hsub
      cases hform.symm.trans h

/-- Casting and then subtracting is `Int.subNatNat`. -/
theorem natCast_sub_eq_subNatNat : ∀ m n : Nat, (m : Int) - (n : Int) = Int.subNatNat m n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by
      show Int.ofNat ((m + 1) + 0) = Int.subNatNat (m + 1) 0
      rw [Int.subNatNat, Nat.zero_sub]
      show Int.ofNat ((m + 1) + 0) = Int.ofNat ((m + 1) - 0)
      rw [Nat.sub_zero, Nat.add_comm, Nat.zero_add]
  | _ + 1, _ + 1 => rfl

theorem natCast_sub_self (n : Nat) : (n : Int) - (n : Int) = 0 :=
  (natCast_sub_eq_subNatNat n n).trans (Int.subNatNat_self n)

theorem natCast_sub_eq_zero {m n : Nat} (h : (m : Int) - (n : Int) = 0) : m = n :=
  subNatNat_eq_zero ((natCast_sub_eq_subNatNat m n).symm.trans h)

theorem add_ne_self_right {n v : Nat} (hv : v ≠ 0) : n + v ≠ n := by
  intro h
  induction n with
  | zero =>
      rw [Nat.zero_add] at h
      exact hv h
  | succ n ih =>
      have h' : Nat.succ (n + v) = Nat.succ n := by
        rw [← Nat.succ_add]
        exact h
      exact ih (Nat.succ.inj h')

theorem natCast_add_ne {n v : Nat} (hv : v ≠ 0) : ((n + v : Nat) : Int) ≠ (n : Int) :=
  fun h => add_ne_self_right hv (ofNat_inj h)

end HaysLedger.Arith
