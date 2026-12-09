import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MarkoffABC

open Real

/-- The logarithm of the ratio appearing in the rational abc inequality. -/
noncomputable def logRatio (k c radical : ℝ) : ℝ := log c - k * log radical

/-- The logarithmic form of the exact identity preceding the four-point bound. -/
theorem primitive_log_identity {a b c g radical : ℝ} (k : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) (hr : 0 < radical) :
    logRatio k c radical =
      (3 * k - 1) * log g + k * log (a * b * c / radical)
        - k * log ((g * a) * (g * b)) - (k - 1) * log (g * c) := by
  unfold logRatio
  rw [log_div (by positivity) hr.ne', log_mul (by positivity) hc.ne',
    log_mul ha.ne' hb.ne', log_mul (by positivity) (by positivity),
    log_mul hg.ne' ha.ne', log_mul hg.ne' hb.ne', log_mul hg.ne' hc.ne']
  ring

/-- The product estimates for T₁T₃ and T₂, in the logarithmic form used below. -/
theorem span_products {x₁ x₂ x₃ x₄ m l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ : ℝ}
    (horder : x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄)
    (h₁₂ : l₁₂ ≤ m + (x₂ - x₁)) (h₁₃ : l₁₃ ≤ m + (x₃ - x₁))
    (h₁₄ : l₁₄ ≤ m + (x₄ - x₁)) (h₂₃ : l₂₃ ≤ m + (x₃ - x₂))
    (h₂₄ : l₂₄ ≤ m + (x₄ - x₂)) (h₃₄ : l₃₄ ≤ m + (x₄ - x₃)) :
    l₁₂ + l₃₄ + (l₁₄ + l₂₃) ≤ 4 * m + 2 * (x₄ - x₁) ∧
      l₁₃ + l₂₄ ≤ 2 * m + 2 * (x₄ - x₁) := by
  exact ⟨by linarith, by linarith [horder.2.1]⟩

/-- Equation (four), from the divisibility-table lower bounds and the determinant
upper bounds. Here w₁ is the weight of the three-equal row. -/
theorem four_point_bound {a b c g radical k m w₀ w₁ w₂ span : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hg : 0 < g) (hr : 0 < radical)
    (hk : 1 ≤ k) (hw : w₀ + w₁ + w₂ = 1)
    (hGcd : (4 * w₀ + 2 * w₁) * log m ≤ log g)
    (hRad : 3 * w₂ * log m ≤ log (a * b * c / radical))
    (hOuter : log ((g * a) * (g * b)) ≤ 4 * log m + 2 * span)
    (hMiddle : log (g * c) ≤ 2 * log m + 2 * span) :
    ((6 * k - 2) * w₀ - (3 * k - 2) * w₂) * log m - (4 * k - 2) * span ≤
      logRatio k c radical := by
  rw [primitive_log_identity k ha hb hc hg hr]
  have h₀ : 0 ≤ 3 * k - 1 := by linarith
  have h₁ : 0 ≤ k := by linarith
  have h₂ : 0 ≤ k - 1 := by linarith
  have hw' : (3 * k - 1) * (w₀ + w₁ + w₂ - 1) * log m = 0 := by rw [hw]; ring
  nlinarith only [mul_le_mul_of_nonneg_left hGcd h₀, mul_le_mul_of_nonneg_left hRad h₁,
    mul_le_mul_of_nonneg_left hOuter h₁, mul_le_mul_of_nonneg_left hMiddle h₂, hw']

/-- Uniform-bound section: the exact expectation with independent sampling. -/
theorem replacement_score (k v : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 4 / 3) :
    (4 - 3 * k) / 8 ≤
      (6 * k - 2) * ((1 + v) / 2) ^ 4 +
        (6 * k - 2) * ((1 - v) / 2) ^ 4 -
        (3 * k - 2) * (6 * ((1 + v) / 2) ^ 2 * ((1 - v) / 2) ^ 2) := by
  have identity :
      (6 * k - 2) * ((1 + v) / 2) ^ 4 + (6 * k - 2) * ((1 - v) / 2) ^ 4 -
          (3 * k - 2) * (6 * ((1 + v) / 2) ^ 2 * ((1 - v) / 2) ^ 2) =
        ((4 - 3 * k) * (1 + v ^ 4) + (54 * k - 24) * v ^ 2) / 8 := by ring
  rw [identity]
  have h₁ : 0 ≤ 4 - 3 * k := by linarith
  have h₂ : 0 ≤ 54 * k - 24 := by linarith
  nlinarith only [mul_nonneg h₁ (show 0 ≤ v ^ 4 by positivity),
    mul_nonneg h₂ (sq_nonneg v)]

/-- The effect of conditioning away repeated indices, given a collision-probability bound. -/
theorem conditioning_loss {unconditional distinct collision probability lo hi k : ℝ}
    (hp : 0 ≤ probability)
    (hcollision : probability ≤ 6 / k)
    (hlo : lo ≤ distinct) (hhi : collision ≤ hi)
    (hrange : hi - lo ≤ 8)
    (hmean : unconditional = (1 - probability) * distinct + probability * collision) :
    unconditional - 48 / k ≤ distinct := by
  have hd : collision - distinct ≤ 8 := by linarith
  have hbound := mul_le_mul_of_nonneg_left hd hp
  have hcost : 8 * probability ≤ 48 / k := by
    calc
      8 * probability ≤ 8 * (6 / k) := mul_le_mul_of_nonneg_left hcollision (by norm_num)
      _ = 48 / k := by ring
  nlinarith only [hmean, hbound, hcost]

/-- The prime coefficient changes by at least −3ε from κ = 1. -/
theorem score_perturbation {w₀ w₂ ε : ℝ}
    (h₀ : 0 ≤ w₀) (h₂ : w₂ ≤ 1) (hε : 0 ≤ ε) :
    4 * w₀ - w₂ - 3 * ε ≤
      (6 * (1 + ε) - 2) * w₀ - (3 * (1 + ε) - 2) * w₂ := by
  nlinarith only [mul_nonneg hε h₀, mul_nonneg hε (sub_nonneg.mpr h₂)]

/-- Conversion of the margin and abc upper bound into the explicit threshold.
The hypothesis on the mean is the lower bound before using L < log (3m). -/
theorem eventual_threshold {m K L score gap mean : ℝ}
    (hm : 1 < m) (hK : 0 < K) (hL : L < log (3 * m)) (hgap : 0 ≤ gap)
    (hMargin : 1 / 200000 < score - gap) (hSmall : gap < 1)
    (hMean : score * log m - gap * L ≤ mean) (habc : mean ≤ log K) :
    m < (3 * K) ^ (200000 : ℕ) := by
  have hm' : 0 < m := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hL.le hgap
  rw [log_mul (by norm_num) hm'.ne'] at h₁
  have h₂ := mul_lt_mul_of_pos_right hMargin (log_pos hm)
  have h₃ := mul_lt_mul_of_pos_right hSmall (log_pos (show (1 : ℝ) < 3 by norm_num))
  have hgoal : log m < 200000 * (log 3 + log K) := by
    nlinarith only [h₁, h₂, h₃, hMean, habc]
  apply (log_lt_log_iff hm' (by positivity)).mp
  rw [log_pow, log_mul (by norm_num) hK.ne']
  exact hgoal

/-- The obstruction's rescaling identity for κ = 1 + ε. -/
theorem obstruction_identity (w₀ w₂ lm span ε : ℝ) :
    ((6 * (1 + ε) - 2) * w₀ - (3 * (1 + ε) - 2) * w₂) * lm -
        (4 * (1 + ε) - 2) * span =
      (1 + 3 * ε / 2) * ((4 * w₀ - w₂) * lm - 2 * span) -
        ε * (3 * w₂ * lm / 2 + span) := by ring

#print axioms four_point_bound
#print axioms eventual_threshold

end MarkoffABC
