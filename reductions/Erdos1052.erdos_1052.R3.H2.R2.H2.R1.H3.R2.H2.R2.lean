import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2
import Mathlib

/-!
# Reduction of step H2 of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2

The target is the uniform bound on the 2-adic valuation n.factorization 2 of a unitary perfect
number. H1 is that target with exactly one substantive extra premise, 7 <= n.factorization 2:
deleting that single implication recovers the target verbatim. It is the large-valuation
regime, which is the open mathematical core.

H2 is the proved complementary bridge. Under the negation of that premise the valuation is at
most 6 by elementary arithmetic, so the constant 6 is a uniform bound for that regime; no
hypothesis of the target and no imported step is used in that proof. main splits an arbitrary
unitary perfect number on the extra premise and combines the two uniform bounds pointwise with
max.

Credit: @PetrouilFan
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2.R2 of step
-- Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H2
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2

/-- The target with one substantive extra premise: the valuation is at least 7. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.factorization 2 → n.factorization 2 ≤ A

/-- The complementary regime: the valuation is below 7, hence uniformly bounded by 6. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 7 ≤ n.factorization 2 → n.factorization 2 ≤ A

lemma small_valuation_bound : H2 := by
  refine ⟨6, ?_⟩
  intro n hn hsmall
  omega

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2.H2 := by
  intro h1 h2
  rcases h1 with ⟨A1, hf1⟩
  rcases h2 with ⟨A2, hf2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn
  by_cases hbig : 7 ≤ n.factorization 2
  · exact (hf1 n hn hbig).trans (Nat.le_max_left A1 A2)
  · exact (hf2 n hn hbig).trans (Nat.le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R2
