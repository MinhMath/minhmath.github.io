import MarkoffABC.Windows

namespace MarkoffABC
open scoped BigOperators
open Appendix

private theorem elementary_ones (n s : ℕ) :
    elementary s (List.replicate n 1) = n.choose s := by
  unfold elementary
  have hh : ∀ l ∈ (List.replicate n (1:ℕ)).sublistsLen s, l.prod = 1 := by
    intro l hl
    apply List.prod_eq_one
    intro a ha
    exact (List.mem_replicate.mp ((List.mem_sublistsLen.mp hl).1.subset ha)).2
  rw [List.map_congr_left hh]
  simp [List.length_sublistsLen]

private theorem window_ones_labels (n : ℕ) (label : ℕ → Bool) (b : Bool) :
    let ws := windowLabel label (List.replicate n 1).zipIdx
    labelWeights b ws = List.replicate (labelWeights b ws).length 1 := by
  intro ws
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro a ha
  have hmem : a ∈ ws.map Prod.snd := List.mem_map.mpr (by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact ⟨y, (List.mem_filter.mp hy).1, rfl⟩)
  change a ∈ (windowLabel label (List.replicate n 1).zipIdx).map Prod.snd at hmem
  rw [windowLabel_weight] at hmem
  exact (List.mem_replicate.mp hmem).2

private theorem desc_four_lower (a : ℕ) :
    (a:ℝ)^4 - 6*(a:ℝ)^3 ≤ 24*(a.choose 4 : ℝ) := by
  by_cases ha : 3 ≤ a
  · have he : (a.descFactorial 4 : ℝ) = 24*(a.choose 4 : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      norm_num
    rw [← he]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    push_cast [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 2 ≤ a by omega),
      Nat.cast_sub ha]
    have h3 : (3:ℝ) ≤ a := by exact_mod_cast ha
    nlinarith only [mul_nonneg (sq_nonneg (a:ℝ)) (show 0 ≤ (a:ℝ)-3 by linarith),
      sq_nonneg (a:ℝ)]
  · interval_cases a <;> norm_num [Nat.choose]

private theorem choose_two_upper (a : ℕ) : 2*(a.choose 2 : ℝ) ≤ (a:ℝ)^2 := by
  have hh := Nat.descFactorial_le_pow a 2
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact_mod_cast hh

private theorem choose_four_upper (a : ℕ) : 24*(a.choose 4 : ℝ) ≤ (a:ℝ)^4 := by
  have hh := Nat.descFactorial_le_pow a 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  exact_mod_cast hh

/-- Counting distinct selections by binomial coefficients gives a uniform
lower bound on their mean prime coefficient. -/
theorem uniform_window_lower {k δ : ℝ} {n : ℕ} (hk : 1 ≤ k) (hk' : k < 4/3)
    (hδ : δ = (4-3*k)/16) (hn : 4 ≤ n) (hlarge : 72 ≤ δ * n)
    (label : ℕ → Bool) :
    δ * (n.choose 4 : ℝ) ≤
      integral (window (List.replicate n 1)) (fun s => (windowWeight s : ℝ))
      (fun s => primeCoefficient k (row (fun i => label s[i.val]!.2))) := by
  rw [window_primeCoefficient]
  let ws := windowLabel label (List.replicate n 1).zipIdx
  let a := (labelWeights true ws).length
  let b := (labelWeights false ws).length
  have hab : a + b = n := by
    have h := labelWeights_filter_length ws
    simpa [ws, windowLabel, a, b] using h
  have habR : (a:ℝ)+b=n := by exact_mod_cast hab
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : (a:ℝ) ≤ n := by linarith
  have hb : (b:ℝ) ≤ n := by linarith
  have hδ₀ : 0 ≤ δ := by rw [hδ]; linarith
  have hA (d : ℕ) : elementary d (labelWeights true ws) = a.choose d := by
    have h : labelWeights true ws = List.replicate a 1 := window_ones_labels n label true
    rw [h, elementary_ones]
  have hB (d : ℕ) : elementary d (labelWeights false ws) = b.choose d := by
    have h : labelWeights false ws = List.replicate b 1 := window_ones_labels n label false
    rw [h, elementary_ones]
  change δ * (n.choose 4 : ℝ) ≤
    (6*k-2) * ((selectionMass ws 0 4 : ℝ) + selectionMass ws 4 0) -
      (3*k-2) * selectionMass ws 2 2
  simp only [selectionMass_factors, hA, hB, Nat.choose_zero_right,
    one_mul, mul_one, Nat.cast_mul]
  have hrep := replacement_score k (2*(a:ℝ)/n-1) hk hk'.le
  have he₁ : (1 + (2*(a:ℝ)/n-1))/2 = (a:ℝ)/n := by ring
  have he₂ : (1 - (2*(a:ℝ)/n-1))/2 = (b:ℝ)/n := by
    field_simp [hnR.ne']
    linarith
  rw [he₁, he₂, div_pow, div_pow, div_pow, div_pow] at hrep
  have hrep' :
      2*δ*(n:ℝ)^4 ≤ (6*k-2)*((a:ℝ)^4+(b:ℝ)^4) - (3*k-2)*6*(a:ℝ)^2*(b:ℝ)^2 := by
    rw [hδ]
    have hpow : 0 < (n:ℝ)^4 := by positivity
    have he : (6*k-2)*((a:ℝ)^4/(n:ℝ)^4) + (6*k-2)*((b:ℝ)^4/(n:ℝ)^4) -
        (3*k-2)*(6*((a:ℝ)^2/(n:ℝ)^2)*((b:ℝ)^2/(n:ℝ)^2)) =
        ((6*k-2)*((a:ℝ)^4+(b:ℝ)^4)-(3*k-2)*6*(a:ℝ)^2*(b:ℝ)^2)/(n:ℝ)^4 := by
      field_simp
    rw [he, le_div_iff₀ hpow] at hrep
    linarith only [hrep]
  have hL := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (n:ℝ)^3 by positivity)
  have hG := mul_le_mul_of_nonneg_left (choose_four_upper n) hδ₀
  have h₀ : 0 ≤ 6*k-2 := by linarith
  have h₂ : 0 ≤ 3*k-2 := by linarith
  have ha3 : (a:ℝ)^3 ≤ (n:ℝ)^3 := by gcongr
  have hb3 : (b:ℝ)^3 ≤ (n:ℝ)^3 := by gcongr
  have hErr : 6*(6*k-2)*((a:ℝ)^3+(b:ℝ)^3) ≤ 72*(n:ℝ)^3 := by
    calc
      _ ≤ 6*(6*k-2)*(2*(n:ℝ)^3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 72*(n:ℝ)^3 := by
        nlinarith only [mul_nonneg (show 0 ≤ 6-(6*k-2) by linarith)
          (show 0 ≤ (n:ℝ)^3 by positivity)]
  have hMonoA := mul_le_mul_of_nonneg_left (desc_four_lower a) h₀
  have hMonoB := mul_le_mul_of_nonneg_left (desc_four_lower b) h₀
  have hAB : 24*((a.choose 2 : ℝ)*(b.choose 2 : ℝ)) ≤ 6*(a:ℝ)^2*(b:ℝ)^2 := by
    have h := mul_le_mul (choose_two_upper a) (choose_two_upper b) (by positivity) (by positivity)
    nlinarith only [h]
  have hMonoAB := mul_le_mul_of_nonneg_left hAB h₂
  nlinarith only [hrep', hL, hG, hErr, hMonoA, hMonoB, hMonoAB]

theorem exists_short_block {r n : ℕ} (hr : 0<r) (x : ℕ → ℝ) (L : ℝ)
    (h : x (r*n) - x 0 ≤ L) :
    ∃ j < r, x ((j+1)*n) - x (j*n) ≤ L / r := by
  by_contra! hall
  have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.range r)
    ⟨0, Finset.mem_range.mpr hr⟩ (fun j hj => hall j (Finset.mem_range.mp hj))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  have hcast : (r:ℝ) ≠ 0 := by positivity
  have hsub := Finset.sum_range_sub (fun j => x (j*n)) r
  simp only [zero_mul] at hsub
  rw [hsub, mul_div_cancel₀ _ hcast] at hh
  exact (not_lt_of_ge h) hh

theorem uniform_bound {k K : ℝ} (hk : 1 < k) (hk' : k < 4/3)
    (habc : ABCWithConstant k K) :
    ∃ B : ℕ, ∀ m : ℕ, multiplicity m ≤ B := by
  let δ : ℝ := (4-3*k)/16
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (72 / δ)
  let n := max n₀ 4
  have hn : 4 ≤ n := le_max_right _ _
  have hn' : 72 ≤ δ * n := by
    have hcast : (n₀:ℝ) ≤ n := by exact_mod_cast (le_max_left n₀ 4)
    have hh := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hn₀ hcast)
    nlinarith only [hh]
  obtain ⟨r, hr⟩ := exists_nat_gt (8/δ)
  have hr₀ : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have hR : 0 < r := by exact_mod_cast hr₀
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (2 * Real.log K / δ))
  refine ⟨max 2 (max M (r*n)), fun m => ?_⟩
  by_cases hm : 2 < m
  · by_cases hmult : r*n+1 ≤ multiplicity m
    · obtain ⟨Q, ho, hQ⟩ := Point.exists_ordered_representations hm hmult
      let P := fun i : ℕ => Q ⟨i % (r*n+1), Nat.mod_lt _ (by omega)⟩
      let x := fun i => (P i).x
      have hx (i : ℕ) (hi : i ≤ r*n) : 0 < x i ∧ x i < Point.period m/2 := hQ _
      have hmono (i j : ℕ) (hij : i < j) (hj : j ≤ r*n) : x i < x j := by
        apply ho
        change i % (r*n+1) < j % (r*n+1)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hij
      have hmR : (2:ℝ) < m := by exact_mod_cast hm
      have hlog : 0 < Real.log (m:ℝ) := Real.log_pos (by linarith)
      have hLm : Point.period m ≤ 2 * Real.log m := by
        have hh := (largerRoot_bounds (show (1:ℝ) < m by linarith)).2
        have hl : 0 < largerRoot (m:ℝ) := lt_trans (by linarith : (0:ℝ)<2*m)
          (largerRoot_bounds (show (1:ℝ)<m by linarith)).1
        have hh' := Real.log_lt_log hl hh
        rw [Real.log_mul (by norm_num) (by linarith)] at hh'
        have h3 := Real.log_le_log (by norm_num : (0:ℝ)<3)
          (show (3:ℝ) ≤ m by exact_mod_cast (show 3 ≤ m by omega))
        change Real.log (largerRoot (m:ℝ)) ≤ _
        linarith only [hh', h3]
      obtain ⟨j, hj, hblock⟩ := exists_short_block (n := n) hR x (Real.log m)
        (by linarith [(hx (r*n) le_rfl).2, (hx 0 (by omega)).1])
      let B := fun i : ℕ => P (j*n+i)
      let w := List.replicate n 1
      let samples := window w
      let mass := fun s : List (ℕ × ℕ) => (windowWeight s : ℝ)
      let tuples := windowQuad B
      let base := P 0
      have hjn : (j+1)*n ≤ r*n := Nat.mul_le_mul_right _ (by omega)
      have hOrd : ∀ s ∈ samples, StrictMono (fun i => (tuples s i).x) := by
        apply window_order
        intro a b hab hb
        rw [show w.length = n by simp [w]] at hb
        apply hmono _ _ (by omega)
        rw [Nat.add_mul, one_mul] at hjn
        omega
      have hMass : (samples.map mass).sum = (n.choose 4 : ℝ) := by
        rw [window_total_real, (elementary_coefficients w).2.2.2, elementary_ones]
      have hPrime := integral_prime_lower base samples mass tuples
        (lower := δ * (n.choose 4 : ℝ)) (k := k)
        (fun p _ => uniform_window_lower hk.le hk' rfl hn hn' (Point.sign p base ∘ B))
      have hSpan := integral_mono samples (mass := mass) (f := fun s => span (tuples s))
        (g := fun _ => Real.log m / r) (fun _ _ => by positivity) (by
          intro s hs
          obtain ⟨a,b,c,d,rfl⟩ := window_four (List.mem_sublistsLen.mp hs).2
          have ha : a.2 < n := by simpa [w] using window_bounds hs a (by simp)
          have hd : d.2 < n := by simpa [w] using window_bounds hs d (by simp)
          change x (j*n+d.2) - x (j*n+a.2) ≤ _
          have h1 : x (j*n+d.2) ≤ x ((j+1)*n) :=
            (hmono _ _ (by rw [Nat.add_mul, one_mul]; omega) hjn).le
          have h2 : x (j*n) ≤ x (j*n+a.2) := by
            by_cases ha0 : a.2 = 0
            · simp [ha0]
            · apply (hmono _ _ (by omega) _).le
              rw [Nat.add_mul, one_mul] at hjn
              omega
          linarith only [h1, h2, hblock])
      rw [integral_const, hMass] at hSpan
      have hUpper := integral_abc (show 1 < m by omega) hk.le habc base samples mass tuples
        (fun _ _ => by positivity) hOrd
      rw [hMass] at hUpper
      have hC : 0 < (n.choose 4:ℝ) := by exact_mod_cast Nat.choose_pos hn
      have hPenalty : (4*k-2) * (Real.log m / r) ≤ δ/2 * Real.log m := by
        have hr' := (div_lt_iff₀ hδ).mp hr
        have hcoef : (4*k-2) / r ≤ δ/2 :=
          (div_le_iff₀ hr₀).mpr (by nlinarith only [hr', hk'])
        simpa only [div_mul_eq_mul_div, mul_div_assoc] using
          mul_le_mul_of_nonneg_right hcoef hlog.le
      have hTot := mul_le_mul_of_nonneg_left hPenalty hC.le
      have hSpan' := mul_le_mul_of_nonneg_left hSpan (show 0 ≤ 4*k-2 by linarith)
      have hFinal : δ/2*Real.log m ≤ Real.log K := by
        apply le_of_mul_le_mul_left (a := (n.choose 4:ℝ)) _ hC
        nlinarith only [hTot, hSpan', hPrime, hUpper]
      have hLogBound : Real.log m ≤ 2 * Real.log K / δ := by
        apply (le_div_iff₀ hδ).mpr
        nlinarith only [hFinal]
      have hmBound := Real.exp_le_exp.mpr hLogBound
      rw [Real.exp_log (by linarith : (0:ℝ)<m)] at hmBound
      have hnat : m ≤ M := by exact_mod_cast (hmBound.trans hM.le)
      exact (multiplicity_le_sqrt m).trans ((Nat.sqrt_le_self m).trans
        (hnat.trans ((le_max_left M (r*n)).trans (le_max_right _ _))))
    · exact (show multiplicity m ≤ r*n by omega).trans
        ((le_max_right M (r*n)).trans (le_max_right _ _))
  · exact (multiplicity_le_sqrt m).trans ((Nat.sqrt_le_self m).trans
      ((show m ≤ 2 by omega).trans (le_max_left _ _)))

#print axioms uniform_bound
end MarkoffABC
