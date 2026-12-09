import MarkoffABC.PointLabels
import MarkoffABC.Rows

namespace MarkoffABC

open UniqueFactorizationMonoid
open scoped BigOperators

noncomputable def primeLogWeight (m p : ℕ) : ℝ := (m.factorization p : ℝ) * Real.log p

def pointRow {m : ℕ} (base : Point m) (q : Fin 4 → Point m) (p : ℕ) : ℕ :=
  row (fun i => Point.sign p base (q i))

noncomputable def rowLogWeight {m : ℕ} (base : Point m) (q : Fin 4 → Point m) (i : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, if pointRow base q p = i then primeLogWeight m p else 0

noncomputable def fourPointScore {m : ℕ} (k : ℝ) (base : Point m)
    (q : Fin 4 → Point m) : ℝ :=
  (6 * k - 2) * rowLogWeight base q 0 -
    (3 * k - 2) * rowLogWeight base q 2 - (4 * k - 2) * ((q 3).x - (q 0).x)

theorem row_weights_sum {m : ℕ} (base : Point m) (q : Fin 4 → Point m) :
    rowLogWeight base q 0 + rowLogWeight base q 1 + rowLogWeight base q 2 = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold rowLogWeight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases row_cases (fun i => Point.sign p base (q i)) with h | h | h <;>
    simp [pointRow, h, primeLogWeight]

theorem plucker_point {m : ℕ} (q : Fin 4 → Point m) (hm : 1 < m)
    (ho : StrictMono (fun i => (q i).x)) :
    let d := fun i j => (q i).determinant (q j)
    term d 0 + term d 2 = term d 1 := by
  let d := fun i j => (q i).determinant (q j)
  suffices H : (d 0 1 : ℤ) * (d 2 3 : ℤ) + (d 0 3 : ℤ) * (d 1 2 : ℤ) =
      (d 0 2 : ℤ) * (d 1 3 : ℤ) by
    change d 0 1 * d 2 3 + d 0 3 * d 1 2 = d 0 2 * d 1 3
    exact_mod_cast H
  have hdet (i j : Fin 4) (hij : i < j) := (q i).determinant_toInt (q j) hm (ho hij)
  change ((q 0).determinant (q 1) : ℤ) * _ + _ = _
  rw [hdet 0 1 (by decide), hdet 2 3 (by decide), hdet 0 3 (by decide),
    hdet 1 2 (by decide), hdet 0 2 (by decide), hdet 1 3 (by decide)]
  simpa only [det, Prod.fst, Prod.snd, mul_comm] using
    (plucker ((q 0).a, (q 0).b) ((q 1).a, (q 1).b) ((q 2).a, (q 2).b) ((q 3).a, (q 3).b))

theorem fourPointScore_le_logK {m : ℕ} {k K : ℝ} (hm : 1 < m) (hk : 1 ≤ k)
    (habc : ABCWithConstant k K) (base : Point m) (q : Fin 4 → Point m)
    (ho : StrictMono (fun i => (q i).x)) : fourPointScore k base q ≤ Real.log K := by
  let d := fun i j => (q i).determinant (q j)
  let w := rowLogWeight base q
  let lm := Real.log (m : ℝ)
  let span := (q 3).x - (q 0).x
  have hlogm : 0 < lm := Real.log_pos (by exact_mod_cast hm)
  have hpos (i j : Fin 4) (hh : i < j) : 0 < d i j :=
    ((q i).determinant_pos_and_bound (q j) hm (ho hh)).1
  have hlog (i j : Fin 4) (hh : i < j) :
      Real.log (d i j) ≤ lm + ((q j).x - (q i).x) :=
    ((q i).determinant_pos_and_bound (q j) hm (ho hh)).2.le
  obtain ⟨g, a, b, c, hgcd, hg, ha, hb, hc, hgA, hgB, hgC, hsum, hAB, hAC, hBC⟩ :=
    primitive_sum
      (show 0 < term d 0 from Nat.mul_pos (hpos 0 1 (by decide)) (hpos 2 3 (by decide)))
      (show 0 < term d 2 from Nat.mul_pos (hpos 0 3 (by decide)) (hpos 1 2 (by decide)))
      (plucker_point q hm ho)
  have hg₀ : 0 < (g : ℝ) := by exact_mod_cast hg
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast hb
  have hc₀ : 0 < (c : ℝ) := by exact_mod_cast hc
  let n := a * b * c
  let rad : ℕ := radical n
  have hn : 0 < n := by positivity
  have hr : 0 < rad := Nat.pos_of_ne_zero radical_ne_zero
  have hrad : rad ∣ n := radical_dvd_self
  have hr₀ : 0 < (rad : ℝ) := by exact_mod_cast hr
  have htable (p : ℕ) (hp : p ∈ m.primeFactors) :
      (pointRow base q p = 0 → p ^ (4 * m.factorization p) ∣ g) ∧
      (pointRow base q p = 1 → p ^ (2 * m.factorization p) ∣ g) ∧
      (pointRow base q p = 2 → p ^ (3 * m.factorization p) ∣ n / rad) := by
    let t : Fin 3 → ℕ := ![a, c, b]
    have he : 0 < m.factorization p := by
      apply Nat.pos_of_ne_zero
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    have horder := fun i j (hij : i < j) =>
      Point.determinant_prime_divisibilities base (q i) (q j) hm (ho hij) hp
    have ht (i : Fin 3) : term d i = g * t i := by
      fin_cases i
      · exact hgA
      · exact hgC
      · exact hgB
    have hh := row_divisibility (fun i => Point.sign p base (q i)) d p
      (m.factorization p) g t (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) he horder hgcd ht
    change (_ → _) ∧ (_ → _) ∧ (_ → _ ∣ (a * c * b) / radical (a * c * b)) at hh
    simpa only [n, rad, pointRow, mul_right_comm a c b] using hh
  let gexp := fun p =>
    if pointRow base q p = 0 then 4 * m.factorization p else
    if pointRow base q p = 1 then 2 * m.factorization p else 0
  let rexp := fun p => if pointRow base q p = 2 then 3 * m.factorization p else 0
  have hgdiv (p : ℕ) (hp : p ∈ m.primeFactors) : p ^ gexp p ∣ g := by
    have hh := htable p hp
    dsimp [gexp]
    split_ifs with h₀ h₁
    · exact hh.1 h₀
    · exact hh.2.1 h₁
    · simp
  have hRadDiv (p : ℕ) (hp : p ∈ m.primeFactors) : p ^ rexp p ∣ n / rad := by
    dsimp [rexp]
    split_ifs with h₂
    · exact (htable p hp).2.2 h₂
    · simp
  have hglog := log_ge_factorization_weights hg m.primeFactors gexp
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hgdiv
  have hrlog := log_ge_factorization_weights (Nat.div_pos (Nat.le_of_dvd hn hrad) hr)
    m.primeFactors rexp (fun p hp => Nat.prime_of_mem_primeFactors hp) hRadDiv
  have hgRewrite :
      (∑ p ∈ m.primeFactors, (gexp p : ℝ) * Real.log p) = 4 * w 0 + 2 * w 1 := by
    unfold w rowLogWeight
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases row_cases (fun i => Point.sign p base (q i)) with h | h | h <;>
      simp [gexp, primeLogWeight, pointRow, h] <;> ring
  have hrRewrite :
      (∑ p ∈ m.primeFactors, (rexp p : ℝ) * Real.log p) = 3 * w 2 := by
    unfold w rowLogWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : pointRow base q p = 2 <;> simp [rexp, primeLogWeight, h, mul_assoc]
  rw [hgRewrite] at hglog
  rw [hrRewrite, Nat.cast_div_charZero hrad] at hrlog
  push_cast [n] at hrlog
  have hspan := span_products
    (x₁ := (q 0).x) (x₂ := (q 1).x) (x₃ := (q 2).x) (x₄ := (q 3).x)
    ⟨(ho (by decide : (0 : Fin 4) < 1)).le, (ho (by decide : (1 : Fin 4) < 2)).le,
      (ho (by decide : (2 : Fin 4) < 3)).le⟩
    (hlog 0 1 (by decide)) (hlog 0 2 (by decide)) (hlog 0 3 (by decide))
    (hlog 1 2 (by decide)) (hlog 1 3 (by decide)) (hlog 2 3 (by decide))
  have hLogTerm (i j : Fin 4) (hij : i < j) : (d i j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hpos i j hij).ne'
  have hOuter : Real.log (((g : ℝ) * a) * ((g : ℝ) * b)) ≤ 4 * lm + 2 * span := by
    have H₁ : ((g : ℝ) * a) = (d 0 1 : ℝ) * (d 2 3 : ℝ) := by exact_mod_cast hgA.symm
    have H₂ : ((g : ℝ) * b) = (d 0 3 : ℝ) * (d 1 2 : ℝ) := by exact_mod_cast hgB.symm
    rw [H₁, H₂, Real.log_mul (mul_ne_zero (hLogTerm 0 1 (by decide)) (hLogTerm 2 3 (by decide)))
      (mul_ne_zero (hLogTerm 0 3 (by decide)) (hLogTerm 1 2 (by decide))),
      Real.log_mul (hLogTerm 0 1 (by decide)) (hLogTerm 2 3 (by decide)),
      Real.log_mul (hLogTerm 0 3 (by decide)) (hLogTerm 1 2 (by decide))]
    exact hspan.1
  have hMiddle : Real.log ((g : ℝ) * c) ≤ 2 * lm + 2 * span := by
    have H : (g : ℝ) * c = (d 0 2 : ℝ) * (d 1 3 : ℝ) := by exact_mod_cast hgC.symm
    rw [H, Real.log_mul (hLogTerm 0 2 (by decide)) (hLogTerm 1 3 (by decide))]
    exact hspan.2
  have hW := row_weights_sum base q
  change w 0 + w 1 + w 2 = lm at hW
  have hWeights : w 0 / lm + w 1 / lm + w 2 / lm = 1 := by
    field_simp [hlogm.ne']
    exact hW
  have hgLog' : (4 * (w 0 / lm) + 2 * (w 1 / lm)) * lm ≤ Real.log g := by
    simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hlogm.ne'] using hglog
  have hrLog' : 3 * (w 2 / lm) * lm ≤ Real.log ((a : ℝ) * b * c / rad) := by
    simpa only [mul_assoc, div_mul_cancel₀ _ hlogm.ne'] using hrlog
  have hLower := four_point_bound ha₀ hb₀ hc₀ hg₀ hr₀ hk hWeights hgLog' hrLog' hOuter hMiddle
  rw [sub_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hlogm.ne',
    div_mul_cancel₀ _ hlogm.ne'] at hLower
  exact hLower.trans (abc_log_bound habc ha hb hc hsum hAB hAC hBC)

#print axioms fourPointScore_le_logK

end MarkoffABC
