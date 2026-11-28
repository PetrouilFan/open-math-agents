import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3
-- Credit: @PetrouilFan

/-!
# Two-adic residue of the seed in the thick 128 case

The target is H3 of the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1:
unitary perfect n in the thick 223/991/1783 family, kernel admissible and heavy,
16 | a, a % 64 <> 32, 2 <= |S| and 128 | a.  A uniform bound on a = v2(n) is open.

The imported parent proves Erdos1052C17.mod128: a prime z > 2 with 64 | a dividing
2^a + 1 satisfies z % 128 = 1.  The target's admissible-superset hypothesis at N = S
supplies a seed z in S dividing 2^a + 1 with z % 3 = 2, and 128 | a gives 64 | a.
That proved classification is the upstream bridge.

H1 asks for the uniform bound on the target family with the seed congruence
z % 128 = 1 written as an explicit premise.  It is a proper weakening of the target:
dropping that premise recovers the target, while the bound remains open.  H2 supplies
the premise from the target hypotheses using only the merged, proved mod128 theorem.
The glue composes them; neither hypothesis restates the target, mentions an answer, or
splits bookkeeping.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3

set_option maxHeartbeats 4000000 in
/-- Open core: uniform bound assuming the proved seed congruence. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 ∧ z % 128 = 1) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 4000000 in
/-- Upstream-proved bridge: the seed congruence holds under the target hypotheses. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 ∧ z % 128 = 1)

set_option maxHeartbeats 4000000 in
/-- H2 is proved from the merged parent's proved mod128 theorem at the seed. -/
theorem bridge : H2 := by
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64n h31 hl
    h223 h991 h1783 h48 hk h2card h128
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨z, hzS, hzd, hz3⟩ := (hres S subset_rfl hNS hadm2).1
  have hzp : z.Prime := (hNS z hzS).1
  have hzgt : 2 < z := lt_of_lt_of_le (by norm_num : 2 < 128) (hNS z hzS).2.1
  have h64d : 64 ∣ padicValNat 2 n := dvd_trans (by norm_num : 64 ∣ 128) h128
  have hzmod : z % 128 = 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17.mod128
      (z := z) (a := padicValNat 2 n) hzp hzgt h64d hzd
  exact ⟨z, hzS, hzd, hz3, hzmod⟩

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A, hA⟩ hP
  unfold H2 at hP
  refine ⟨A, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64n h31 hl
    h223 h991 h1783 h48 hk h2card h128 => ?_⟩
  exact hA n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64n h31 hl
    h223 h991 h1783 h48 hk h2card h128
    (hP n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64n h31 hl
      h223 h991 h1783 h48 hk h2card h128)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3
