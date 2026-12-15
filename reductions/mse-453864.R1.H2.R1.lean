import OMAReductions.R_mse_453864_R1

-- Reduction mse-453864.R1.H2.R1 of step mse-453864.R1.H2
-- Credit: @PetrouilFan
--
-- The parent H2 is `IsSquare(L_k) ↔ y ≡ ±(p-1)/2 (mod 8)` for p ≡ 7 (mod 8).
-- Here the elementary half `IsSquare(L_k) ↔ L_k = (-2)^k` is PROVED inside this
-- file (from `lucas_k_sq`, `neg_two_pow_k_isSquare` and `-1` being a non-square
-- since p ≡ 3 (mod 4)), so the two hypotheses are exactly the two directions of
-- the remaining sign/class-group statement `L_k = (-2)^k ↔ y ≡ ±(p-1)/2 (mod 8)`.

namespace OMA.R_mse_453864_R1_H2_R1

open OMA.S_mse_453864
open OMA.R_mse_453864_R1

/-- Forward sign direction: `L_k = (-2)^k` forces `y ≡ ±(p-1)/2 (mod 8)`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 7 →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ((lucas ((p + 1) / 4) : ℤ) : ZMod p) = (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p) →
        (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8])

/-- Backward sign direction: `y ≡ ±(p-1)/2 (mod 8)` forces `L_k = (-2)^k`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 7 →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]) →
        ((lucas ((p + 1) / 4) : ℤ) : ZMod p) = (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p)

/-- Elementary half: for `p % 8 = 7`, `IsSquare(L_k) ↔ L_k = (-2)^k`.
`L_k^2 = ((-2)^k)^2` gives `L_k = ±(-2)^k`, `(-2)^k` is a square, and `-1` is not
a square mod `p` because `p % 4 = 3`. -/
lemma isSquare_lucas_iff (p : ℕ) (hp : p.Prime) (hmod : p % 20 = 3 ∨ p % 20 = 7)
    (h8 : p % 8 = 7) :
    IsSquare ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ↔
      ((lucas ((p + 1) / 4) : ℤ) : ZMod p) = (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ^ 2
      = ((((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p)) ^ 2 := lucas_k_sq p hp hmod
  have hsqB : IsSquare ((((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p)) :=
    neg_two_pow_k_isSquare p hp hmod
  set L : ZMod p := ((lucas ((p + 1) / 4) : ℤ) : ZMod p) with hL
  set B : ZMod p := (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p) with hB
  have hsq' : L ^ 2 = B ^ 2 := by rw [hL, hB]; exact hsq
  have hsqB' : IsSquare B := by rw [hB]; exact hsqB
  have h4 : p % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd p (by norm_num : (4 : ℕ) ∣ 8), h8]
  have hBne : B ≠ 0 := by
    intro h0
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd : (p : ℤ) ∣ ((-2 : ℤ) ^ ((p + 1) / 4)) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((-2 : ℤ) ^ ((p + 1) / 4)) p).mp h0
      simpa [hB] using this
    have h2 : (p : ℤ) ∣ -2 := hpint.dvd_of_dvd_pow hdvd
    have h2' : (p : ℤ) ∣ 2 := by simpa using h2
    have hpn : p ∣ 2 := by exact_mod_cast h2'
    have := Nat.le_of_dvd (by norm_num) hpn
    omega
  have hcases : L = B ∨ L = -B := by
    have h : (L - B) * (L + B) = 0 := by linear_combination hsq'
    rcases mul_eq_zero.mp h with h | h
    · left; linear_combination h
    · right; linear_combination h
  constructor
  · intro hLsq
    rcases hcases with h | h
    · exact h
    · exfalso
      have hneg : IsSquare (-B) := by rw [← h]; exact hLsq
      obtain ⟨r, hr⟩ := hneg
      obtain ⟨s, hs⟩ := hsqB'
      have hsne : s ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hs
        exact hBne hs
      have hxy : r ^ 2 = -s ^ 2 := by
        rw [pow_two, pow_two]
        calc r * r = -B := hr.symm
          _ = -(s * s) := by rw [hs]
      exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hsne hxy) h4
  · intro h
    rw [h]
    exact hsqB'

theorem main : H1 → H2 → OMA.R_mse_453864_R1.H2 := by
  intro h1 h2 p hp hmod h8 x y hxy
  have hel := isSquare_lucas_iff p hp hmod h8
  constructor
  · intro hL
    exact h1 p hp hmod h8 x y hxy (hel.mp hL)
  · intro hy
    exact hel.mpr (h2 p hp hmod h8 x y hxy hy)

end OMA.R_mse_453864_R1_H2_R1
