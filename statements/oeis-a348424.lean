import Mathlib

/-!
# A348424: prime offsets above primorials

Source: https://oeis.org/A348424
Credit: @joehalloweenflorida

Let `P = A002110(n)` be the product of the first `n` primes. The mechanism of the entry tries the
primes `q` above the largest prime factor of `P` in increasing order and stops at the first one for
which `P + q` is prime. The term is `a(n) = π(q) - n`, the index of that prime `q` minus `n`
(for example `A002110(7) = 510510`, `q = 19`, the 8th prime, so `a(7) = 1`; for `n = 0`, `P = 1`
has no prime factor and `q = 2`, so `a(0) = 1`). This reproduces all 80 listed terms.
(The entry's name speaks of the gap `A035345(n) - A002110(n)` and of `0` when that gap is
composite; on the listed range the gap is always that prime `q`, and the conjectures below are
stated, as in the entry, in terms of the mechanism.)

Conjecture 1: the mechanism always returns a prime after finitely many iterations, i.e. for every
`n` there is a prime `q`, larger than every prime factor of `A002110(n)`, with `A002110(n) + q`
prime.

Conjecture 2: terms are always less than the associated offset, which the entry's example makes
precise as the largest prime factor of the base primorial (`n = 33`: largest prime factor `137`,
term `84 < 137`). For `n ≥ 1` that largest prime factor is the `n`-th prime.
-/

namespace OMA.S_oeis_a348424

/-- `A002110(n)`: the product of the first `n` primes (`A002110(0) = 1`). -/
noncomputable def primorialFirst (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A prime offset that stops the mechanism at step `n`: `q` is prime, larger than every prime
factor of `A002110(n)`, and `A002110(n) + q` is prime. -/
def GoodOffset (n q : ℕ) : Prop :=
  q.Prime ∧ (∀ p ∈ (primorialFirst n).primeFactors, p < q) ∧ (primorialFirst n + q).Prime

/-- Conjecture 1: the mechanism always stops (every term exists). Conjecture 2: for `n ≥ 1`, if `q`
is the first offset at which it stops, the term `π(q) - n` is less than the `n`-th prime, the largest
prime factor of `A002110(n)`. -/
theorem main :
    (∀ n : ℕ, ∃ q : ℕ, GoodOffset n q) ∧
    (∀ n q : ℕ, 1 ≤ n → GoodOffset n q → (∀ r < q, ¬ GoodOffset n r) →
      Nat.primeCounting q - n < Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a348424
