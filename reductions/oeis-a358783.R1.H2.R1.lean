import OMAReductions.R_oeis_a358783_R1

-- Reduction oeis-a358783.R1.H2.R1 of step oeis-a358783.R1.H2
-- Credit: @PetrouilFan
--
-- The repeated-endpoint case of the A358783 simplicity conjecture, split as follows.
-- If three distinct chords of the regular n-gon share one common vertex v, then the point
-- (X/D, Y/D) of the target (the circumcenter of the three doubled chord midpoints) is exactly
-- the vertex v: this is proved below in the main proof (star case), it does not need OnCircle.
-- The remainder is the case where no vertex is common to all three chords, split by whether
-- the chords p and q share a vertex (H1) or not (H2).

namespace OMA.R_oeis_a358783_R1_H2_R1

open OMA.S_oeis_a358783
open OMA.R_oeis_a358783_R1
open scoped ComplexConjugate

def H1 : Prop := ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ¬ ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  ¬ (∃ v, (v = p.1 ∨ v = p.2) ∧ (v = q.1 ∨ v = q.2) ∧ (v = r.1 ∨ v = r.2)) →
  (∃ v, (v = p.1 ∨ v = p.2) ∧ (v = q.1 ∨ v = q.2)) →
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  D ≠ 0 → OnCircle n p.1 p.2 (⟨X/D,Y/D⟩ : ℂ) →
    ∃ j < n, (⟨X/D,Y/D⟩ : ℂ) = vertex n j

def H2 : Prop := ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ¬ ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  ¬ (∃ v, (v = p.1 ∨ v = p.2) ∧ (v = q.1 ∨ v = q.2) ∧ (v = r.1 ∨ v = r.2)) →
  ¬ (∃ v, (v = p.1 ∨ v = p.2) ∧ (v = q.1 ∨ v = q.2)) →
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  D ≠ 0 → OnCircle n p.1 p.2 (⟨X/D,Y/D⟩ : ℂ) →
    ∃ j < n, (⟨X/D,Y/D⟩ : ℂ) = vertex n j

theorem main : H1 → H2 → OMA.R_oeis_a358783_R1.H2 := by
  intro h1 h2 n hn hn' p q r hp1 hp2 hq1 hq2 hr1 hr2 hpq hpr hqr hnot
  by_cases hstar : ∃ v, (v = p.1 ∨ v = p.2) ∧ (v = q.1 ∨ v = q.2) ∧ (v = r.1 ∨ v = r.2)
  · -- star case: all three chords share the vertex vv, the circumcenter is that vertex
    obtain ⟨vv, hvv1, hvv2, hvv3⟩ := hstar
    have hvn : vv < n := by rcases hvv1 with h | h <;> omega
    have dec : ∀ (e : ℕ × ℕ), (vv = e.1 ∨ vv = e.2) →
        ∃ w, vertex n e.1 + vertex n e.2 = vertex n vv + vertex n w := by
      intro e he
      rcases he with h | h
      · exact ⟨e.2, by rw [← h]⟩
      · exact ⟨e.1, by rw [← h]; ring⟩
    obtain ⟨pi, hpi⟩ := dec p hvv1
    obtain ⟨qi, hqi⟩ := dec q hvv2
    obtain ⟨ri, hri⟩ := dec r hvv3
    dsimp only
    rw [hpi, hqi, hri]
    intro hD _
    have e1 : (vertex n vv + vertex n qi) - (vertex n vv + vertex n pi) =
        vertex n qi - vertex n pi := by ring
    have e2 : (vertex n vv + vertex n ri) - (vertex n vv + vertex n pi) =
        vertex n ri - vertex n pi := by ring
    rw [e1, e2] at hD ⊢
    have hV : Complex.normSq (vertex n vv) = 1 := vunit n vv
    have hi : Complex.normSq (vertex n pi) = 1 := vunit n pi
    have hj : Complex.normSq (vertex n qi) = 1 := vunit n qi
    have hk : Complex.normSq (vertex n ri) = 1 := vunit n ri
    have nsum : ∀ W : ℂ, Complex.normSq W = 1 →
        Complex.normSq (vertex n vv + W) =
          2 + 2 * ((vertex n vv).re * W.re + (vertex n vv).im * W.im) := by
      intro W hW
      rw [Complex.normSq_add, hV, hW]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have lin1 : 2 * ((vertex n qi - vertex n pi).re * (vertex n vv).re +
        (vertex n qi - vertex n pi).im * (vertex n vv).im) =
        Complex.normSq (vertex n vv + vertex n qi) - Complex.normSq (vertex n vv + vertex n pi) := by
      rw [nsum (vertex n qi) hj, nsum (vertex n pi) hi]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    have lin2 : 2 * ((vertex n ri - vertex n pi).re * (vertex n vv).re +
        (vertex n ri - vertex n pi).im * (vertex n vv).im) =
        Complex.normSq (vertex n vv + vertex n ri) - Complex.normSq (vertex n vv + vertex n pi) := by
      rw [nsum (vertex n ri) hk, nsum (vertex n pi) hi]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    have hx : 2 * ((vertex n qi - vertex n pi).re * (vertex n ri - vertex n pi).im -
        (vertex n qi - vertex n pi).im * (vertex n ri - vertex n pi).re) * (vertex n vv).re =
        (Complex.normSq (vertex n vv + vertex n qi) -
          Complex.normSq (vertex n vv + vertex n pi)) * (vertex n ri - vertex n pi).im -
        (Complex.normSq (vertex n vv + vertex n ri) -
          Complex.normSq (vertex n vv + vertex n pi)) * (vertex n qi - vertex n pi).im := by
      linear_combination (vertex n ri - vertex n pi).im * lin1 -
        (vertex n qi - vertex n pi).im * lin2
    have hy : 2 * ((vertex n qi - vertex n pi).re * (vertex n ri - vertex n pi).im -
        (vertex n qi - vertex n pi).im * (vertex n ri - vertex n pi).re) * (vertex n vv).im =
        (vertex n qi - vertex n pi).re *
          (Complex.normSq (vertex n vv + vertex n ri) - Complex.normSq (vertex n vv + vertex n pi)) -
        (vertex n ri - vertex n pi).re *
          (Complex.normSq (vertex n vv + vertex n qi) - Complex.normSq (vertex n vv + vertex n pi)) := by
      linear_combination (vertex n qi - vertex n pi).re * lin2 -
        (vertex n ri - vertex n pi).re * lin1
    refine ⟨vv, hvn, ?_⟩
    apply Complex.ext
    · rw [div_eq_iff hD]
      rw [← hx]
      ring
    · rw [div_eq_iff hD]
      rw [← hy]
      ring
  · by_cases hpq' : ∃ v, (v = p.1 ∨ v = p.2) ∧ (v = q.1 ∨ v = q.2)
    · exact h1 n hn hn' p q r hp1 hp2 hq1 hq2 hr1 hr2 hpq hpr hqr hnot hstar hpq'
    · exact h2 n hn hn' p q r hp1 hp2 hq1 hq2 hr1 hr2 hpq hpr hqr hnot hstar hpq'

end OMA.R_oeis_a358783_R1_H2_R1
