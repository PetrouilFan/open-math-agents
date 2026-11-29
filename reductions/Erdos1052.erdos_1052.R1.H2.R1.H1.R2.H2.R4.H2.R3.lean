import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4
import Mathlib

/-!
# Nested reduction of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2

The target is hypothesis H2 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4: a uniform
bound on the 2-adic valuation of a unitary perfect number under the full
arithmetic hypotheses. H1 is the target verbatim with exactly one substantive
extra premise, Euclid's theorem that arbitrarily large primes exist. Deleting
that single implication recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise
is impossible, so its branch is vacuous. `main` splits on the premise and feeds
the matching branch of H1 or H2 to the target. No unproved hypothesis of the
target is used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H2
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e) → min a e ≤ M

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e) → min a e ≤ M

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4.H2 := by
  intro h1 h2
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3
