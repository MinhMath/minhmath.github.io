import MarkoffABC.Score

namespace MarkoffABC.Appendix

/-- Count the selected positions with the first label. -/
def positiveCount (xs : List (Bool × Nat)) : Nat := (xs.filter Prod.fst).length

/-- The sampling weight of a selection is the product of its position weights. -/
def selectionWeight (xs : List (Bool × Nat)) : Nat := (xs.map Prod.snd).prod

def selectedMass (xs : List (Bool × Nat)) (plus minus : Nat) : Nat :=
  (((xs.sublistsLen (plus + minus)).map fun s =>
    if positiveCount s = plus then selectionWeight s else 0)).sum

theorem selectedMass_eq (xs : List (Bool × Nat)) (plus minus : Nat) :
    selectedMass xs plus minus = selectionMass xs plus minus := by
  induction xs generalizing plus minus with
  | nil =>
    by_cases h : plus + minus = 0
    · have hp : plus = 0 := by omega
      have hn : minus = 0 := by omega
      simp [hp, hn, selectedMass, selectionMass, positiveCount, selectionWeight, List.sublistsLen_zero]
    · obtain ⟨k, hk⟩ : ∃ k, plus + minus = k + 1 := ⟨plus + minus - 1, by omega⟩
      have hne : ¬ (plus = 0 ∧ minus = 0) := by omega
      simp [selectedMass, selectionMass, hk, hne]
  | cons x xs ih =>
    obtain ⟨label, weight⟩ := x
    cases label
    · cases minus with
      | zero =>
        cases plus with
        | zero => simpa [selectedMass, selectionMass, positiveCount, selectionWeight, List.sublistsLen_zero] using ih 0 0
        | succ plus =>
          unfold selectedMass at ⊢
          rw [Nat.add_zero, List.sublistsLen_succ_cons, List.map_append, List.sum_append]
          have hzero : (((xs.sublistsLen plus).map ((false, weight) :: ·)).map fun s =>
              if positiveCount s = plus + 1 then selectionWeight s else 0).sum = 0 := by
            apply List.sum_eq_zero (by
              intro a ha
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
              have hlen := List.length_of_sublistsLen ht
              have hpc := List.length_filter_le (p := Prod.fst) (l := t)
              have hh : positiveCount ((false, weight) :: t) ≠ plus + 1 := by
                simp [positiveCount]
                omega
              simp [hh])
          rw [hzero, add_zero]
          simpa [selectedMass, selectionMass] using ih (plus + 1) 0
      | succ minus =>
        have htake :
            (((xs.sublistsLen (plus + minus)).map ((false, weight) :: ·)).map fun s =>
              if positiveCount s = plus then selectionWeight s else 0).sum =
              weight * selectedMass xs plus minus := by
          simp only [List.map_map, Function.comp_def, positiveCount, List.filter_cons,
            Bool.false_eq_true, ↓reduceIte, selectionWeight, List.map_cons, List.prod_cons,
            selectedMass, ← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro t _
          split <;> simp_all
        unfold selectedMass
        rw [Nat.add_succ, List.sublistsLen_succ_cons, List.map_append, List.sum_append, htake]
        change selectedMass xs plus (minus + 1) + weight * selectedMass xs plus minus = _
        rw [ih, ih]
        rfl
    · cases plus with
      | zero =>
        cases minus with
        | zero => simpa [selectedMass, selectionMass, positiveCount, selectionWeight, List.sublistsLen_zero] using ih 0 0
        | succ minus =>
          unfold selectedMass
          rw [Nat.zero_add, List.sublistsLen_succ_cons, List.map_append, List.sum_append]
          simp only [List.map_map, Function.comp_def, positiveCount, List.filter_cons,
            ↓reduceIte, List.length_cons, Nat.add_one_ne_zero]
          simpa [selectedMass, selectionMass, positiveCount] using ih 0 (minus + 1)
      | succ plus =>
        have htake :
            (((xs.sublistsLen (plus + minus)).map ((true, weight) :: ·)).map fun s =>
              if positiveCount s = plus + 1 then selectionWeight s else 0).sum =
              weight * selectedMass xs plus minus := by
          simp only [List.map_map, Function.comp_def, positiveCount, List.filter_cons,
            ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff, selectionWeight,
            List.map_cons, List.prod_cons, selectedMass, ← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro t _
          split <;> simp_all
        unfold selectedMass
        rw [Nat.succ_add, List.sublistsLen_succ_cons, List.map_append, List.sum_append, htake]
        rw [show plus + minus + 1 = (plus + 1) + minus by omega]
        change selectedMass xs (plus + 1) minus + weight * selectedMass xs plus minus = _
        rw [ih, ih]
        rfl

/-- The mass of selections crossing a cut is the total minus the two
masses that lie entirely on either side. -/
theorem cut_mass (xs : List (Bool × Nat)) :
    (((xs.sublistsLen 4).map fun s =>
      if positiveCount s = 0 ∨ positiveCount s = 4 then 0 else selectionWeight s)).sum +
        elementary 4 (labelWeights true xs) + elementary 4 (labelWeights false xs) =
      ((xs.sublistsLen 4).map selectionWeight).sum := by
  have hdisjoint (s : List (Bool × Nat)) :
      (if positiveCount s = 0 ∨ positiveCount s = 4 then 0 else selectionWeight s) +
      (if positiveCount s = 4 then selectionWeight s else 0) +
      (if positiveCount s = 0 then selectionWeight s else 0) = selectionWeight s := by
    split_ifs <;> omega
  have hp := selectedMass_eq xs 4 0
  have hn := selectedMass_eq xs 0 4
  rw [selectionMass_factors, elementary_zero, mul_one] at hp
  rw [selectionMass_factors, elementary_zero, one_mul] at hn
  rw [← hp, ← hn]
  unfold selectedMass
  simp only [Nat.add_zero, Nat.zero_add, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun s _ => hdisjoint s))

theorem map_sublistsLen_commute {α β : Type} (f : α → β) (xs : List α) (n : Nat) :
    (xs.map f).sublistsLen n = (xs.sublistsLen n).map (List.map f) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [List.sublistsLen_zero]
  | cons x xs ih =>
    cases n with
    | zero => simp [List.sublistsLen_zero]
    | succ n =>
      simp [List.sublistsLen_succ_cons, ih, List.map_map, Function.comp_def]

theorem total_selection_weight (xs : List (Bool × Nat)) :
    ((xs.sublistsLen 4).map selectionWeight).sum = elementary 4 (xs.map Prod.snd) := by
  simp only [elementary, map_sublistsLen_commute, List.map_map, Function.comp_def]
  rfl

def scoreOfSelection (xs : List (Bool × Nat)) : Int :=
  if positiveCount xs = 0 ∨ positiveCount xs = 4 then 4
  else if positiveCount xs = 2 then -1 else 0

theorem weighted_selection_score (xs : List (Bool × Nat)) :
    ((xs.sublistsLen 4).map fun s => scoreOfSelection s * (selectionWeight s : Int)).sum =
      score (coefficients (labelWeights true xs)) (coefficients (labelWeights false xs)) := by
  rw [score_is_selection_numerator, ← selectedMass_eq xs 4 0, ← selectedMass_eq xs 0 4,
    ← selectedMass_eq xs 2 2]
  simp only [selectedMass, show 2 + 2 = 4 from rfl,
    Nat.cast_list_sum, List.map_map, Function.comp_def, sub_eq_add_neg]
  rw [← List.sum_map_add, ← List.sum_map_mul_left, ← neg_one_mul, ← List.sum_map_mul_left, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  unfold scoreOfSelection
  split_ifs <;> push_cast <;> omega

end MarkoffABC.Appendix
