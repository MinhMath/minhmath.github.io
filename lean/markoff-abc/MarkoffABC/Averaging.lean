import MarkoffABC.Quadruples

namespace MarkoffABC

open scoped BigOperators

theorem sum_of_advances (x : ℕ → ℝ) (n h : ℕ) (L : ℝ)
    (hperiod : ∀ j, x (j + n) = x j + L) :
    (∑ j ∈ Finset.range n, (x (j + h) - x j)) = h * L := by
  have telescopes (j s : ℕ) :
      (∑ i ∈ Finset.range s, (x (i + j + 1) - x (i + j))) = x (j + s) - x j := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show s + j = j + s by omega, show j + (s + 1) = j + s + 1 by omega]
      ring
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      (∑ j ∈ Finset.range n, (x (j + (h + 1)) - x j)) =
          (∑ j ∈ Finset.range n, (x (j + h) - x j)) +
            (∑ j ∈ Finset.range n, (x (j + h + 1) - x (j + h))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.add_assoc]
        ring
      _ = (↑(h + 1) : ℝ) * L := by
        rw [ih, telescopes, hperiod]
        push_cast
        ring

/-- The mean of an ordered quadruple's four-point estimate is still
bounded by log K for any finite probability weights. -/
theorem mean_fourPointScore_upper {m : ℕ} {k K : ℝ} {ι : Type*}
    (hm : 1 < m) (hk : 1 ≤ k) (habc : ABCWithConstant k K)
    (base : Point m) (samples : Finset ι) (probability : ι → ℝ)
    (hnonnegative : ∀ i ∈ samples, 0 ≤ probability i)
    (hprobability : (∑ i ∈ samples, probability i) = 1)
    (q : ι → Fin 4 → Point m) (horder : ∀ i ∈ samples, StrictMono (fun j => (q i j).x)) :
    (∑ i ∈ samples, probability i * fourPointScore k base (q i)) ≤ Real.log K := by
  calc
    (∑ i ∈ samples, probability i * fourPointScore k base (q i)) ≤
        ∑ i ∈ samples, probability i * Real.log K := by
      exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (fourPointScore_le_logK hm hk habc base (q i) (horder i hi)) (hnonnegative i hi))
    _ = Real.log K := by rw [← Finset.sum_mul, hprobability, one_mul]

theorem row_weight_nonnegative {m : ℕ} (base : Point m) (q : Fin 4 → Point m) (r : ℕ) :
    0 ≤ rowLogWeight base q r := by
  apply Finset.sum_nonneg
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hp₀ := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast h)
  unfold primeLogWeight
  split_ifs <;> positivity

private theorem mean_affine {ι : Type*} (s : Finset ι) (probability f g : ι → ℝ)
    (a b : ℝ) :
    (∑ i ∈ s, probability i * (f i - a - b * g i)) =
      (∑ i ∈ s, probability i * f i) - a * (∑ i ∈ s, probability i) -
        b * (∑ i ∈ s, probability i * g i) := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The final implication for the bound of 499 with the two estimates for
the chosen distribution stated as hypotheses. -/
theorem eventual_bound_from_weighted_quadruples {m : ℕ} {K : ℝ} {ι : Type*}
    (hm : 1 < m) (habc : ABCWithConstant (1 + 1 / 100000000) K)
    (base : Point m) (samples : Finset ι) (probability : ι → ℝ)
    (hnonnegative : ∀ i ∈ samples, 0 ≤ probability i)
    (hprobability : (∑ i ∈ samples, probability i) = 1)
    (q : ι → Fin 4 → Point m) (horder : ∀ i ∈ samples, StrictMono (fun j => (q i j).x))
    (hPrime : appendixScore * Real.log m ≤
      ∑ i ∈ samples, probability i * (4 * rowLogWeight base (q i) 0 - rowLogWeight base (q i) 2))
    (hSpan : (∑ i ∈ samples, probability i * ((q i 3).x - (q i 0).x)) ≤
      appendixGap * Point.period m / 2) :
    (m : ℝ) < (3 * K) ^ (200000 : ℕ) := by
  let ε : ℝ := 1 / 100000000
  let mean := ∑ i ∈ samples, probability i * fourPointScore (1 + ε) base (q i)
  have hUpper : mean ≤ Real.log K :=
    mean_fourPointScore_upper hm (by norm_num [ε]) habc base samples probability
      hnonnegative hprobability q horder
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hPos : 0 < largerRoot (m : ℝ) := by linarith [(largerRoot_bounds hm').1]
  have hL : Point.period m < Real.log (3 * m) := Real.log_lt_log hPos (largerRoot_bounds hm').2
  apply eventual_bound_from_mean hm' habc.1 hL _ hUpper
  have hPt (i : ι) : rowLogWeight base (q i) 2 ≤ Real.log m := by
    have hsum := row_weights_sum base (q i)
    linarith only [hsum, row_weight_nonnegative base (q i) 0,
      row_weight_nonnegative base (q i) 1]
  have hEach (i : ι) (hi : i ∈ samples) :
      probability i * (4 * rowLogWeight base (q i) 0 - rowLogWeight base (q i) 2
        - 3 * ε * Real.log m - (4 * (1 + ε) - 2) * ((q i 3).x - (q i 0).x)) ≤
      probability i * fourPointScore (1 + ε) base (q i) := by
    apply mul_le_mul_of_nonneg_left _ (hnonnegative i hi)
    unfold fourPointScore
    have h₁ := mul_nonneg (show 0 ≤ 6 * ε by norm_num [ε])
      (row_weight_nonnegative base (q i) 0)
    have h₂ := mul_nonneg (show 0 ≤ 3 * ε by norm_num [ε]) (sub_nonneg.mpr (hPt i))
    nlinarith only [h₁, h₂]
  have hMean := Finset.sum_le_sum hEach
  change _ ≤ mean at hMean
  rw [mean_affine samples probability
    (fun i => 4 * rowLogWeight base (q i) 0 - rowLogWeight base (q i) 2)
    (fun i => (q i 3).x - (q i 0).x) (3 * ε * Real.log m) (4 * (1 + ε) - 2),
    hprobability, mul_one] at hMean
  have hNonneg : 0 ≤ 4 * (1 + ε) - 2 := by norm_num [ε]
  have hSpan' := mul_le_mul_of_nonneg_left hSpan hNonneg
  rw [show (3 : ℝ) / 100000000 = 3 * ε by norm_num [ε],
    show (2 : ℝ) / 100000000 = 2 * ε by norm_num [ε]]
  change (appendixScore - 3 * ε) * Real.log m -
      (1 + 2 * ε) * appendixGap * Point.period m ≤ mean
  calc
    _ = appendixScore * Real.log m - 3 * ε * Real.log m -
          (4 * (1 + ε) - 2) * (appendixGap * Point.period m / 2) := by ring
    _ ≤ (∑ i ∈ samples, probability i *
          (4 * rowLogWeight base (q i) 0 - rowLogWeight base (q i) 2)) -
          3 * ε * Real.log m -
          (4 * (1 + ε) - 2) * ∑ i ∈ samples, probability i * ((q i 3).x - (q i 0).x) :=
        sub_le_sub (sub_le_sub_right hPrime _) hSpan'
    _ ≤ mean := hMean

#print axioms sum_of_advances
#print axioms eventual_bound_from_weighted_quadruples

end MarkoffABC
