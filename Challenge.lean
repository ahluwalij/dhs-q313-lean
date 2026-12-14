module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-!
# Damásdi–Héger–Szőnyi Question 3.13 — Challenge Specification

Damásdi, Héger, and Szőnyi (2013, Question 3.13) asked whether the Zarankiewicz
number at near-plane dimensions satisfies
`z(q^2 + 1, q^2 + q + 1) ≤ q(q^2 + q + 1) + 1`, with equality whenever a
projective plane of order `q` exists.

This Challenge states two results using only standard Mathlib primitives
(`Fintype`, `Fintype.card`, `Finset.sum`, `ℤ`, `Fin`) with zero custom
definitions:

1. `DHS.Palomar.allOrders`: For every integer `q ≥ 5` (with no assumption that a
   projective plane of order `q` exists), every rectangle-free `0`–`1` matrix of
   size `(q^2 + 1) × (q^2 + q + 1)` contains at most `q(q^2 + q + 1) + 1` ones.
2. `DHS.Palomar.exact_strip_q5`: For order `q = 5` and every `26 ≤ t ≤ 31`, the
   exact Zarankiewicz number is `z(t, 31) = 6t`, witnessed by the cyclic
   difference set `{0, 1, 3, 8, 12, 18} (mod 31)`.
-/

namespace DHS.Palomar

/-- For every integer order `q ≥ 5`, every rectangle-free `0`–`1` matrix of size
`(q^2 + 1) × (q^2 + q + 1)` has at most `q(q^2 + q + 1) + 1` ones, resolving
Question 3.13 of Damásdi, Héger, and Szőnyi (2013) without assuming the existence
of a projective plane of order `q`. -/
theorem allOrders {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℤ)
    (hbin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hfree : ∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c)
    (q : ℤ) (hq : 5 ≤ q)
    (hI : (Fintype.card I : ℤ) = q * q + 1)
    (hJ : (Fintype.card J : ℤ) = q * q + q + 1) :
    ∑ i : I, ∑ j : J, A i j ≤ q * (q * q + q + 1) + 1 := by
  sorry

/-- Exact Zarankiewicz strip for order `q = 5`: for every `26 ≤ t ≤ 31`, every
rectangle-free `t × 31` `0`–`1` matrix has at most `6t` ones, and there exists a
rectangle-free `t × 31` `0`–`1` matrix achieving `6t` ones. -/
theorem exact_strip_q5 (t : ℕ) (lo : 26 ≤ t) (hi : t ≤ 31) :
    (∀ A : Fin t → Fin 31 → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c) →
      (∑ i : Fin t, ∑ j : Fin 31, A i j) ≤ 6 * (t : ℤ)) ∧
    (∃ A : Fin t → Fin 31 → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c) ∧
      (∑ i : Fin t, ∑ j : Fin 31, A i j) = 6 * (t : ℤ)) := by
  sorry

end DHS.Palomar

end
