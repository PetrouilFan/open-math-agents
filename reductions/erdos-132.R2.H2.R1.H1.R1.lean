import OMAReductions.R_erdos_132_R2_H2_R1

-- Reduction erdos-132.R2.H2.R1.H1.R1 of step erdos-132.R2.H2.R1.H1
-- Credit: @PetrouilFan
--
-- The parent H1 bounds the multiplicity of each of the k largest distances under
-- its hypotheses. Rank 1 (the largest distance) is unconditional - the merged
-- pairMultiplicity_le_of_upper_rank with m = 0 - and is PROVED inside this file.
-- The open content starts at rank 2:
--   H1: rank 2, the second largest distance (Erdos's second-distance problem;
--       best known Vesztergombi mu_2 <= 3n/2);
--   H2: ranks 3..k.

namespace OMA.R_erdos_132_R2_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Rank 2: for the second largest distance the multiplicity is at most the
number of points. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ A.card / 2 + k →
    A.card < (4 * k - 3) * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A).card →
    ∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)),
      ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card = 1 →
      OMA.S_erdos_132.pairMultiplicity A d ≤ A.card

/-- Ranks 3..k: all smaller distances among the k largest. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ A.card / 2 + k →
    A.card < (4 * k - 3) * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A).card →
    ∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)),
      2 ≤ ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card →
      ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card < k →
      OMA.S_erdos_132.pairMultiplicity A d ≤ A.card

theorem main : H1 → H2 → OMA.R_erdos_132_R2_H2_R1.H1 := by
  intro hrank2 hrank3 k hk A hdist hP d hd hcnt
  have hdpos : 0 < d := by
    obtain ⟨⟨x, y⟩, hxy, hxy'⟩ := Finset.mem_image.mp hd
    have hne : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    rw [← hxy']
    exact dist_pos.mpr hne
  by_cases hzero : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card = 0
  · -- rank 1: the largest distance
    have h := OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank A hdpos (m := 0)
      (by omega)
    simpa using h
  · have hpos : 0 < ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card :=
      Nat.pos_of_ne_zero hzero
    by_cases hone : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card = 1
    · -- rank 2: the second largest distance
      exact hrank2 k hk A hdist hP d hd hone
    · -- ranks 3..k
      exact hrank3 k hk A hdist hP d hd (by omega) hcnt

end OMA.R_erdos_132_R2_H2_R1_H1_R1
