module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
import AllOrders

public section

/-!
# Damásdi–Héger–Szőnyi Question 3.13 — Proved Solution

Connects the definition-free statements in `Challenge.lean` to the full
column-local deletion proof in `lean/AllOrders.lean` (`DHS.allOrders`) and the
order-5 strip theorem in `lean/DHS.lean` (`DHS.exact_strip`).
-/

namespace DHS.Palomar

theorem allOrders {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℤ)
    (hbin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hfree : ∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c)
    (q : ℤ) (hq : 5 ≤ q)
    (hI : (Fintype.card I : ℤ) = q * q + 1)
    (hJ : (Fintype.card J : ℤ) = q * q + q + 1) :
    ∑ i : I, ∑ j : J, A i j ≤ q * (q * q + q + 1) + 1 :=
  DHS.allOrders A hbin hfree q hq hI hJ

theorem exact_strip_q5 (t : ℕ) (lo : 26 ≤ t) (hi : t ≤ 31) :
    (∀ A : Fin t → Fin 31 → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) →
      (∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c) →
      (∑ i : Fin t, ∑ j : Fin 31, A i j) ≤ 6 * (t : ℤ)) ∧
    (∃ A : Fin t → Fin 31 → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i r j c, A i j = 1 → A i c = 1 → A r j = 1 → A r c = 1 → i = r ∨ j = c) ∧
      (∑ i : Fin t, ∑ j : Fin 31, A i j) = 6 * (t : ℤ)) :=
  DHS.exact_strip t lo hi

end DHS.Palomar

end
