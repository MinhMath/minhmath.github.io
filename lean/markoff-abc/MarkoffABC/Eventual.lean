import MarkoffABC.ChoiceAverage

namespace MarkoffABC
open scoped BigOperators
open Appendix

noncomputable def reflectedIntegral (X : ℕ → ℝ) (c : Choice) : ℝ :=
  ∑ j ∈ Finset.range 501, (reflectedGap c j : ℝ) * (X (j+1) - X j)

theorem sum_reflected (X : ℕ → ℝ) (L : ℝ) (c : Choice) :
    gapIntegral X c + gapIntegral (fun j => L - X (501-j)) c =
      2 * reflectedIntegral X c := by
  have hreverse : gapIntegral (fun j => L-X (501-j)) c =
      ∑ j ∈ Finset.range 501, (choiceGap c (500-j) : ℝ) * (X (j+1)-X j) := by
    unfold gapIntegral
    rw [← Finset.sum_range_reflect (fun j => (choiceGap c (500-j) : ℝ) *
      (X (j+1)-X j)) 501]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < 501 := Finset.mem_range.mp hj
    change (choiceGap c j : ℝ) * ((L - X (501-(j+1)))-(L-X (501-j))) =
        (choiceGap c (500-(500-j)) : ℝ) * (X (500-j+1)-X (500-j))
    rw [show 500-(500-j) = j by omega, show 501-(j+1) = 500-j by omega,
      show 501-j = 500-j+1 by omega]
    ring
  rw [hreverse]
  unfold gapIntegral reflectedIntegral
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectedGap, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  ring

theorem integral_mul_right {α : Type*} (xs : List α) (mass f : α → ℝ) (c : ℝ) :
    integral xs mass (fun a => f a * c) = integral xs mass f * c := by
  simpa only [mul_comm _ c] using integral_mul xs mass f c

theorem averaged_gap {X : ℕ → ℝ} {L : ℝ}
    (h0 : X 0 = 0) (h501 : X 501 = L/2)
    (hnonneg : ∀ j < 501, 0 ≤ X (j+1)-X j) :
    integral choices (fun c => (c.weight : ℝ)) (reflectedIntegral X) ≤
      (mixtureWeight : ℝ) * appendixGap * (L/2) := by
  unfold reflectedIntegral
  rw [integral_finset_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range 501, (mixtureWeight : ℝ) * appendixGap * (X (j+1)-X j) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [integral_mul_right]
      exact mul_le_mul_of_nonneg_right (choice_gap_real j (Finset.mem_range.mp hj))
        (hnonneg j (Finset.mem_range.mp hj))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub, h0, h501, sub_zero]

theorem eventual_bound {K : ℝ} (habc : ABCWithConstant (1+1/100000000) K)
    {m : ℕ} (hm : (3*K)^(200000:ℕ) ≤ (m:ℝ)) : multiplicity m ≤ 499 := by
  by_contra! hr
  have hmult : 500 ≤ multiplicity m := by omega
  have hm₂ : 2 < m := by
    have h := (multiplicity_le_sqrt m).trans (Nat.sqrt_le_self m)
    omega
  obtain ⟨S, hs, hx⟩ := Point.exists_ordered_representations hm₂ hmult
  let Q := fun i : ℕ => S ⟨i % 500, Nat.mod_lt _ (by decide)⟩
  let X : ℕ → ℝ := fun j => if j = 0 then 0 else if j ≤ 500 then (Q (j-1)).x else Point.period m/2
  let L := Point.period m
  let base := Q 0
  let ε : ℝ := 1/100000000
  have hm₁ : 1 < m := by omega
  have hε : 0 ≤ ε := by norm_num [ε]
  have hX0 : X 0 = 0 := by simp [X]
  have hX501 : X 501 = L/2 := by norm_num [X, L]
  have hXL (i : ℕ) (hi : i < 500) : (Q i).x = X (i+1) := by
    simp only [X, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [if_pos (by omega)]
  have hQ (i : ℕ) : 0 < (Q i).x ∧ (Q i).x < L/2 := hx _
  have hMono (i j : ℕ) (hij : i < j) (hj : j < 500) : (Q i).x < (Q j).x := by
    apply hs
    change i%500 < j%500
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj]
  have hnonneg (j : ℕ) (hj : j < 501) : 0 ≤ X (j+1)-X j := by
    by_cases h0 : j = 0
    · subst j
      rw [hX0, ← hXL 0 (by decide)]
      linarith [(hQ 0).1]
    by_cases h500 : j = 500
    · subst j
      rw [hX501, ← hXL 499 (by decide)]
      linarith [(hQ 499).2]
    · have hPrev := hXL (j-1) (by omega)
      rw [show j-1+1=j by omega] at hPrev
      rw [← hXL j (by omega), ← hPrev]
      exact sub_nonneg.mpr (hMono _ _ (by omega) (by omega)).le
  have left_bound (c : Choice) (hc : c ∈ choices) :
      ((choiceScore c : ℝ)-3*ε) * Real.log m - (4*(1+ε)-2)*gapIntegral X c ≤ Real.log K := by
    apply one_choice_abc hm₁ hε habc base Q X hXL hMono
      (fun i _ => by rw [hX0]; exact (hQ i).1)
      (fun i => (Q i.val).reflect.translate) _ _ c hc
    · intro i
      rw [Point.x_translate _ hm₁, Point.x_reflect _ hm₁, hX0]
      ring
    · intro p hp hp2 i
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rw [Point.sign_translate _ _ hdvd,
        Point.sign_reflect_odd _ _ (Nat.prime_of_mem_primeFactors hp) hdvd hp2]
  let Y : ℕ → ℝ := fun j => L - X (501-j)
  let T := fun i : ℕ => (Q (499-i)).reflect
  have hT (i : ℕ) : (T i).x = L - (Q (499-i)).x :=
    Point.x_reflect _ hm₁
  have right_bound (c : Choice) (hc : c ∈ choices) :
      ((choiceScore c : ℝ)-3*ε) * Real.log m - (4*(1+ε)-2)*gapIntegral Y c ≤ Real.log K := by
    apply one_choice_abc hm₁ hε habc base T Y _ _ _ (fun i => (T i.val).reflect) _ _ c hc
    · intro i hi
      rw [hT]
      change L - (Q (499-i)).x = L - X (501-(i+1))
      rw [show 501-(i+1) = (499-i)+1 by omega, ← hXL _ (by omega)]
    · intro i j hij hj
      rw [hT, hT]
      exact sub_lt_sub_left (hMono (499-j) (499-i) (by omega) (by omega)) L
    · intro i _
      rw [hT]
      change L - X 501 < L - (Q (499-i)).x
      rw [hX501]
      linarith [(hQ (499-i)).2]
    · intro i
      rw [Point.x_reflect _ hm₁]
      change L-(T i.val).x = 2*(L-X 501)-(T i.val).x
      rw [hX501]
      ring
    · intro p hp hp2 i
      rw [Point.sign_reflect_odd _ _ (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) hp2]
  have both (c : Choice) (hc : c ∈ choices) :
      Real.log m * ((choiceScore c : ℝ)-3*ε) -
        (4*(1+ε)-2)*reflectedIntegral X c ≤ Real.log K := by
    have hsum := sum_reflected X L c
    change gapIntegral X c + gapIntegral Y c = _ at hsum
    nlinarith only [left_bound c hc, right_bound c hc,
      congrArg (fun z : ℝ => (4*(1+ε)-2)*z) hsum]
  have hAvg := integral_mono choices (mass := fun c => (c.weight : ℝ))
    (f := fun c => Real.log m * ((choiceScore c : ℝ)-3*ε) -
        (4*(1+ε)-2)*reflectedIntegral X c) (g := fun _ => Real.log K)
    (fun _ _ => by positivity) both
  rw [integral_sub, integral_mul, integral_sub, integral_const, integral_mul,
    integral_const, choice_score_real, choice_mass_real] at hAvg
  have hGap := averaged_gap hX0 hX501 hnonneg
  have hcoef : 0 ≤ 4*(1+ε)-2 := by linarith
  have ht := mul_le_mul_of_nonneg_left hGap hcoef
  have hW : 0 < (mixtureWeight : ℝ) := by norm_num [mixtureWeight_value]
  have hlower : (appendixScore-3*ε)*Real.log m -
       (1+2*ε)*appendixGap*L ≤ Real.log K := by
    apply le_of_mul_le_mul_left (a := (mixtureWeight : ℝ)) _ hW
    calc
      _ = Real.log m * ((mixtureWeight : ℝ) * appendixScore -
          (mixtureWeight : ℝ) * (3*ε)) -
          (4*(1+ε)-2) * ((mixtureWeight : ℝ) * appendixGap * (L/2)) := by ring
      _ ≤ Real.log m * ((mixtureWeight : ℝ) * appendixScore -
          (mixtureWeight : ℝ) * (3*ε)) -
          (4*(1+ε)-2) * integral choices (fun c => (c.weight : ℝ)) (reflectedIntegral X) :=
        sub_le_sub_left ht _
      _ ≤ _ := hAvg
  have hmR : (1:ℝ) < m := by exact_mod_cast hm₁
  have hPeriod : L < Real.log (3*m) := by
    have hroot := largerRoot_bounds hmR
    exact Real.log_lt_log (by linarith [hroot.1]) hroot.2
  have hb := eventual_bound_from_mean hmR habc.1 hPeriod
    (by simpa [ε, mul_div_assoc] using hlower) le_rfl
  exact (not_lt_of_ge hm) hb

#print axioms eventual_bound
end MarkoffABC
