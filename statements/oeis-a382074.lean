import Mathlib

/-!
# A382074: a(n) is the number of solutions to phi(x) + phi(n-x) = phi(n) where 1 <= x <= floor(n/2).

Source: https://oeis.org/A382074 (and https://oeis.org/A065381)
Credit: @agchua (original formalization)

A382074 (Felix Huber, Mar 22 2025, offset 1) records one conjecture, in its formula section and
again in a comment:
  Conjecture: a(2*A065381(n)) = 0 for n > 1.
A065381 (offset 1) is the sequence of primes not of the form p + 2^k with p prime and k >= 0
(2, 127, 149, 251, ...); phi is Euler's totient function, `Nat.totient`.

Correction. The earlier statement conjoined the conjecture with every sentence of the comment
around it, including the printed example `a(2*3) = 1`, which is false (a(6) = 0: phi(1) + phi(5)
= 5, phi(2) + phi(4) = 3, phi(3) + phi(3) = 4, phi(6) = 2). Its negation was therefore trivial and
said nothing about the conjecture. The open-review entry of 2026-11-28 ("Second review") flagged
this: "The statement keeps a false typo conjunct (a(2*3)=1) so its negation is trivial ...
restating the target as 'not forall n>1, a(2*A065381(n))=0' would make it a correct routine
disproof". The statement below is exactly the entry's conjecture, with the offsets of both
sequences as printed (n > 1 excludes only A065381(1) = 2).
-/

namespace OMA.S_oeis_a382074

/-- A382074(n): the number of x with 1 ≤ x ≤ n/2 and phi(x) + phi(n-x) = phi(n). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / 2)).filter
    (fun x => Nat.totient x + Nat.totient (n - x) = Nat.totient n)).card

/-- Membership in A065381: p is a prime that is not of the form q + 2^k, q prime, k ≥ 0. -/
def IsA065381 (p : ℕ) : Prop := p.Prime ∧ ∀ q k : ℕ, q.Prime → p ≠ q + 2 ^ k

/-- A065381(n), offset 1: the n-th prime not of the form q + 2^k (q prime, k ≥ 0). -/
noncomputable def A065381 (n : ℕ) : ℕ := Nat.nth IsA065381 (n - 1)

/-- The conjecture of A382074: a(2*A065381(n)) = 0 for every n > 1. -/
theorem main : ∀ n : ℕ, 1 < n → a (2 * A065381 n) = 0 := by
  sorry

end OMA.S_oeis_a382074
