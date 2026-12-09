import MarkoffABC.WindowCuts

namespace MarkoffABC
open scoped BigOperators
open Appendix

/-- The one-sided distribution for a single row of the appendix table. -/
def choiceScore (c : Choice) : ℚ :=
  if c.listNumber = 0 then 1/8 else (reportedMinimum c.listNumber : ℚ) / total c.listNumber

/-- The one-sided coefficient of the j-th gap, with zero outside its window. -/
def choiceGap (c : Choice) (j : ℕ) : ℚ :=
  if c.listNumber = 0 then
    if j < 4 then (endpointCoefficients[j]! : ℚ) / 4 else 0
  else if c.skipped ≤ j ∧ j ≤ c.skipped + (weights c.listNumber).length then
    (windowCut (weights c.listNumber) (j - c.skipped) : ℚ) / total c.listNumber
  else 0

/-- Each appendix choice is averaged with its mirror image. -/
def reflectedGap (c : Choice) (j : ℕ) : ℚ := (choiceGap c j + choiceGap c (500-j))/2

theorem choice_valid (c : Choice) (hc : c ∈ choices) :
    c.listNumber ≤ 4 ∧ c.skipped + (weights c.listNumber).length ≤ 500 := by
  have hh := List.all_eq_true.mp windowsFit c hc
  simpa [points] using hh

theorem total_positive {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 4) : 0 < total t := by
  interval_cases t <;> native_decide

private theorem choice_score_check :
    (choices.map fun c => (c.weight : ℚ) * choiceScore c).sum =
      (weightedScoreNumerator : ℚ) / denominator := by
  native_decide

private theorem choice_gap_check :
    ∀ j : Fin 501, (choices.map fun c => (c.weight : ℚ) * reflectedGap c j).sum ≤
      (7999999 : ℚ)/8 := by
  native_decide

theorem choice_mass_real :
    (choices.map fun c => (c.weight : ℝ)).sum = (mixtureWeight : ℝ) := by
  unfold mixtureWeight
  rw [Nat.cast_list_sum, List.map_map]
  rfl

theorem choice_score_real :
    integral choices (fun c => (c.weight : ℝ)) (fun c => (choiceScore c : ℝ)) =
      (mixtureWeight : ℝ) * appendixScore := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) choice_score_check
  simp only [Rat.cast_list_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, List.map_map,
    Function.comp_def] at h
  unfold integral appendixScore
  rw [h]
  have hw : (mixtureWeight : ℝ) ≠ 0 := by norm_num [mixtureWeight_value]
  field_simp

theorem choice_gap_real (j : ℕ) (hj : j < 501) :
    integral choices (fun c => (c.weight : ℝ)) (fun c => (reflectedGap c j : ℝ)) ≤
      (mixtureWeight : ℝ) * appendixGap := by
  have h := choice_gap_check ⟨j, hj⟩
  have hh : ((choices.map fun c => (c.weight : ℚ) * reflectedGap c j).sum : ℝ) ≤
      ((7999999 : ℚ)/8 : ℝ) := by exact_mod_cast h
  simp only [Rat.cast_list_sum, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul,
    List.map_map, Function.comp_def] at hh
  unfold integral appendixGap
  have hw : (mixtureWeight : ℝ) ≠ 0 := by norm_num [mixtureWeight_value]
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by native_decide)
  have hm : (8:ℝ)*weightedMaxNumerator = 7999999*(denominator : ℝ) := by
    exact_mod_cast weightedMax_value
  calc
    _ ≤ (7999999 : ℝ)/8 := hh
    _ = (mixtureWeight : ℝ) * ((weightedMaxNumerator : ℝ) /
        ((mixtureWeight : ℝ) * denominator)) := by
      field_simp
      linear_combination -hm

#print axioms choice_score_real
#print axioms choice_gap_real
end MarkoffABC
