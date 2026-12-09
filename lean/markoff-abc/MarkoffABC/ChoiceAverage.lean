import MarkoffABC.Certificate
import MarkoffABC.EndpointAverage

namespace MarkoffABC
open scoped BigOperators
open Appendix

noncomputable def gapIntegral (X : ℕ → ℝ) (c : Choice) : ℝ :=
  ∑ j ∈ Finset.range 501, (choiceGap c j : ℝ) * (X (j+1) - X j)

theorem endpoint_gap_integral (X : ℕ → ℝ) (c : Choice) (hc : c.listNumber = 0) :
    gapIntegral X c =
      7/4*(X 1-X 0) + 7/4*(X 2-X 1) + 3/2*(X 3-X 2) + (X 4-X 3) := by
  unfold gapIntegral
  have hs : Finset.range 4 ⊆ Finset.range 501 := Finset.range_mono (by decide)
  rw [← Finset.sum_subset hs (fun j _ hj => by
    have hn : ¬j < 4 := fun h => hj (Finset.mem_range.mpr h)
    simp [choiceGap, hc, hn])]
  norm_num [show (4:ℕ) = 3+1 from rfl, show (3:ℕ) = 2+1 from rfl,
    show (2:ℕ) = 1+1 from rfl, show (1:ℕ) = 0+1 from rfl,
    Finset.sum_range_succ, choiceGap, hc, endpointCoefficients]

theorem window_gap_integral (X : ℕ → ℝ) (c : Choice)
    (hc : c.listNumber ≠ 0) (hfit : c.skipped + (weights c.listNumber).length ≤ 500)
    (ht : 0 < total c.listNumber) :
    (total c.listNumber : ℝ) * gapIntegral X c =
      ∑ j ∈ Finset.range ((weights c.listNumber).length+1),
        (windowCut (weights c.listNumber) j : ℝ) *
          (X (c.skipped+j+1) - X (c.skipped+j)) := by
  let lo := c.skipped
  let n := (weights c.listNumber).length
  change lo + n ≤ 500 at hfit
  unfold gapIntegral
  rw [Finset.mul_sum]
  have hinc : Finset.Ico lo (lo+n+1) ⊆ Finset.range 501 := by
    intro a ha
    rw [Finset.mem_range]
    have := Finset.mem_Ico.mp ha
    omega
  rw [← Finset.sum_subset hinc (fun j _ hj => by
    have hn : ¬ (lo ≤ j ∧ j ≤ lo+n) := fun h => hj (Finset.mem_Ico.mpr (by omega))
    simp [choiceGap, hc, hn, lo, n] )]
  rw [Finset.sum_Ico_eq_sum_range, show lo+n+1-lo = n+1 by omega]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hs : c.skipped ≤ lo+j ∧ lo+j ≤ c.skipped+(weights c.listNumber).length := by
    change lo ≤ lo+j ∧ lo+j ≤ lo+n
    omega
  have hnz : (total c.listNumber : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [choiceGap, if_neg hc, if_pos hs]
  simp only [Rat.cast_div, Rat.cast_natCast]
  change (total c.listNumber : ℝ) * ((↑(windowCut (weights c.listNumber) (lo+j-lo)) /
      total c.listNumber) * (X (lo+j+1)-X (lo+j))) = _
  rw [show lo+j-lo = j by omega, ← mul_assoc, mul_div_cancel₀ _ hnz]

/-- Averaging over one row of the appendix table and one orientation. -/
theorem one_choice_abc {m : ℕ} {K ε : ℝ} (hm : 1 < m) (he : 0 ≤ ε)
    (habc : ABCWithConstant (1+ε) K) (base : Point m)
    (Q : ℕ → Point m) (X : ℕ → ℝ)
    (hX : ∀ i < 500, (Q i).x = X (i+1))
    (hmon : ∀ i j, i < j → j < 500 → (Q i).x < (Q j).x)
    (hpositive : ∀ i < 4, X 0 < (Q i).x)
    (R : Fin 4 → Point m)
    (hR : ∀ i : Fin 4, (R i).x = 2*X 0 - (Q i.val).x)
    (hflip : ∀ p ∈ m.primeFactors, p ≠ 2 → ∀ i : Fin 4,
      Point.sign p base (R i) = !Point.sign p base (Q i.val))
    (c : Choice) (hc : c ∈ choices) :
    ((choiceScore c : ℝ)-3*ε) * Real.log m - (4*(1+ε)-2)*gapIntegral X c ≤ Real.log K := by
  by_cases h0 : c.listNumber = 0
  · let D := fun i : Fin 4 => (Q i.val).x - X 0
    have ht := endpoint_abc hm he habc base (fun i => Q i.val) R D (X 0) 1 (Or.inl rfl)
      (fun i j hij => sub_lt_sub_right (hmon _ _ hij (by have := j.isLt; omega)) _)
      (fun i => sub_pos.mpr (hpositive _ i.isLt))
      (fun i => by dsimp [D]; ring)
      (fun i => by rw [hR]; dsimp [D]; ring) hflip
    rw [endpoint_gap_integral X c h0]
    simp only [choiceScore, h0, if_true, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have h1 := hX 0 (by decide)
    have h2 := hX 1 (by decide)
    have h3 := hX 2 (by decide)
    have h4 := hX 3 (by decide)
    change (Q 0).x = X 1 at h1
    change (Q 1).x = X 2 at h2
    change (Q 2).x = X 3 at h3
    change (Q 3).x = X 4 at h4
    dsimp [D] at ht
    rw [h1,h2,h3,h4] at ht
    nlinarith only [ht]
  · have hvalid := choice_valid c hc
    have ht₀ : 1 ≤ c.listNumber := by omega
    have ht := total_positive ht₀ hvalid.1
    have htR : (0:ℝ) < total c.listNumber := by exact_mod_cast ht
    let w := weights c.listNumber
    let q := fun i => Q (c.skipped + i)
    let tuples := windowQuad q
    let mass := fun s : List (ℕ × ℕ) => (windowWeight s : ℝ)
    have hQ (i : ℕ) (hi : i < w.length) :
        (q i).x = X (c.skipped+(i+1)) := by
      change i < (weights c.listNumber).length at hi
      have hh := hX (c.skipped+i) (by omega)
      simpa only [q, Nat.add_assoc] using hh
    have horder : ∀ s ∈ window w, StrictMono (fun i => (tuples s i).x) :=
      window_order q (by
        intro i j hij hj
        change j < (weights c.listNumber).length at hj
        exact hmon _ _ (by omega) (by omega))
    have hlow := integral_prime_lower base (window w) mass tuples
      (lower := (reportedMinimum c.listNumber : ℝ)) (k := 1)
      (fun p _ => window_score_lower c.listNumber ht₀ hvalid.1 (Point.sign p base ∘ q))
    have hup := integral_perturbed_abc hm he habc base (window w) mass tuples
      (fun _ _ => by positivity) horder
    have hT : ((window w).map mass).sum = (total c.listNumber : ℝ) :=
      window_total_real w
    have hSpan := window_span q w (fun j => X (c.skipped+j)) hQ
    simp only [w, ← Nat.add_assoc] at hSpan
    rw [← window_gap_integral X c h0 hvalid.2 ht] at hSpan
    rw [hT, hSpan] at hup
    apply le_of_mul_le_mul_left (a := (total c.listNumber : ℝ)) _ htR
    simp only [choiceScore, h0, if_false, Rat.cast_div, Rat.cast_natCast]
    have hcancel : (total c.listNumber : ℝ) * ((reportedMinimum c.listNumber : ℝ) /
        total c.listNumber) = reportedMinimum c.listNumber := mul_div_cancel₀ _ htR.ne'
    nlinarith only [hlow, hup, hcancel,
      congrArg (fun z : ℝ => z * Real.log m) hcancel]

end MarkoffABC
