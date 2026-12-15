import OMAReductions.R_mse_453864_R1

-- Reduction mse-453864.R1.H1.R1 of step mse-453864.R1.H1
-- Credit: @PetrouilFan
--
-- The parent step H1 (p ≡ 3 mod 8) splits into:
--   * this file's H1: the elementary quadratic-character computation
--     `IsSquare (L_k) ↔ L_k ≡ (-2)^k (mod p)` (provable from the parent's
--     `lucas_k_sq`, `neg_two_pow_k_isSquare` and `ZMod.exists_sq_eq_neg_one_iff`), and
--   * this file's H2: the sign determination
--     `L_k ≡ (-2)^k (mod p) ↔ y ≡ ±(p-1)/2 (mod 8)`,
--     the quartic-character / class-group content of discriminant -20.

namespace OMA.R_mse_453864_R1_H1_R1

open OMA.S_mse_453864

/-- Elementary half: `L_k^2 ≡ ((-2)^k)^2 (mod p)`, `(-2)^k` is a nonzero square and
`-1` is not, so `L_k` is a square iff it is the positive sign `(-2)^k`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 3 →
    (IsSquare ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ↔
      ((lucas ((p + 1) / 4) : ℤ) : ZMod p) = (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p))

/-- Hard half: the sign of `L_k` against `(-2)^k` is decided by `y mod 8`, where
`2p = x^2 + 5y^2`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 3 →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (((lucas ((p + 1) / 4) : ℤ) : ZMod p) = (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p) ↔
        (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]))

theorem main : H1 → H2 → OMA.R_mse_453864_R1.H1 := by
  intro h1 h2 p hp hmod h8 x y hxy
  exact (h1 p hp hmod h8).trans (h2 p hp hmod h8 x y hxy)

end OMA.R_mse_453864_R1_H1_R1
