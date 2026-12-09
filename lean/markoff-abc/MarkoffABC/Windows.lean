import MarkoffABC.Sampling

namespace MarkoffABC
open scoped BigOperators
open Appendix

def window (w : List ℕ) : List (List (ℕ × ℕ)) := w.zipIdx.sublistsLen 4

def windowWeight (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.fst).prod

def windowLabel (label : ℕ → Bool) (s : List (ℕ × ℕ)) : List (Bool × ℕ) :=
  s.map fun t => (label t.2, t.1)

def windowQuad {m : ℕ} (q : ℕ → Point m) (s : List (ℕ × ℕ)) (i : Fin 4) : Point m :=
  q s[i.val]!.2

theorem window_four {α : Type*} {s : List α} (hs : s.length = 4) :
    ∃ a b c d, s = [a,b,c,d] := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, s⟩⟩⟩⟩ <;>
    simp_all [List.length_eq_zero_iff]

theorem window_bounds {w : List ℕ} {s : List (ℕ × ℕ)} (hs : s ∈ window w) :
    ∀ j ∈ s, j.2 < w.length := by
  intro j hj
  exact List.snd_lt_of_mem_zipIdx ((List.mem_sublistsLen.mp hs).1.subset hj)

theorem window_pairwise {w : List ℕ} {s : List (ℕ × ℕ)} (hs : s ∈ window w) :
    s.Pairwise (fun a b => a.2 < b.2) := by
  apply (List.pairwise_iff_getElem.mpr ?_ :
    w.zipIdx.Pairwise (fun a b => a.2 < b.2)).sublist (List.mem_sublistsLen.mp hs).1
  intro i j hi hj hij
  simpa only [List.getElem_zipIdx, Nat.zero_add] using hij

theorem window_order {m : ℕ} (q : ℕ → Point m) {w : List ℕ}
    (ho : ∀ i j, i < j → j < w.length → (q i).x < (q j).x)
    (s : List (ℕ × ℕ)) (hs : s ∈ window w) : StrictMono (fun i => (windowQuad q s i).x) := by
  have hlen := (List.mem_sublistsLen.mp hs).2
  intro i j hij
  have hi : i.val < s.length := by rw [hlen]; exact i.isLt
  have hj : j.val < s.length := by rw [hlen]; exact j.isLt
  simp only [windowQuad, getElem!_pos s i.val hi, getElem!_pos s j.val hj]
  exact ho _ _ (List.pairwise_iff_getElem.mp (window_pairwise hs) _ _ hi hj hij)
    (window_bounds hs _ (List.getElem_mem hj))

theorem window_total (w : List ℕ) :
    ((window w).map windowWeight).sum = (coefficients w).e4 := by
  rw [(elementary_coefficients w).2.2.2]
  unfold window windowWeight elementary
  rw [← List.zipIdx_map_fst 0 w, map_sublistsLen_commute]
  simp only [List.map_map, Function.comp_def, List.zipIdx_map_fst]

theorem window_total_real (w : List ℕ) :
    ((window w).map fun s => (windowWeight s : ℝ)).sum = (coefficients w).e4 := by
  rw [← window_total, Nat.cast_list_sum, List.map_map]
  rfl

theorem windowLabel_weight (label : ℕ → Bool) (w : List ℕ) :
    (windowLabel label w.zipIdx).map Prod.snd = w := by
  simpa only [windowLabel, List.map_map] using List.zipIdx_map_fst 0 w

theorem window_labelCount (label : ℕ → Bool) {s : List (ℕ × ℕ)} (hs : s.length = 4) :
    twoLabels (fun i => label s[i.val]!.2) = positiveCount (windowLabel label s) := by
  obtain ⟨a,b,c,d,rfl⟩ := window_four hs
  cases h0 : label a.2 <;> cases h1 : label b.2 <;>
    cases h2 : label c.2 <;> cases h3 : label d.2 <;>
    simp [twoLabels, positiveCount, windowLabel, h0, h1, h2, h3]

theorem window_mass (w : List ℕ) (label : ℕ → Bool) (count : ℕ) (hc : count ≤ 4) :
    integral (window w) (fun s => (windowWeight s : ℝ))
      (fun s => if twoLabels (fun i => label s[i.val]!.2) = count then 1 else 0) =
        (selectionMass (windowLabel label w.zipIdx) count (4-count) : ℝ) := by
  rw [← selectedMass_eq]
  unfold selectedMass
  rw [show count + (4 - count) = 4 by omega]
  rw [Nat.cast_list_sum]
  simp only [windowLabel, map_sublistsLen_commute, List.map_map, Function.comp_def]
  unfold integral window
  congr 1
  apply List.map_congr_left
  intro s hs
  change (windowWeight s : ℝ) * (if twoLabels (fun i => label s[i.val]!.2) = count then 1 else 0) =
    (↑(if positiveCount (windowLabel label s) = count then selectionWeight (windowLabel label s) else 0) : ℝ)
  rw [window_labelCount _ (List.mem_sublistsLen.mp hs).2]
  have hh : selectionWeight (windowLabel label s) = windowWeight s := by
    simp [selectionWeight, windowLabel, windowWeight, List.map_map, Function.comp_def]
  rw [hh]
  split_ifs <;> simp

theorem window_primeCoefficient (k : ℝ) (w : List ℕ) (label : ℕ → Bool) :
    integral (window w) (fun s => (windowWeight s : ℝ))
      (fun s => primeCoefficient k (row (fun i => label s[i.val]!.2))) =
      (6*k-2) * ((selectionMass (windowLabel label w.zipIdx) 0 4 : ℝ) +
        selectionMass (windowLabel label w.zipIdx) 4 0) -
        (3*k-2) * selectionMass (windowLabel label w.zipIdx) 2 2 := by
  rw [← window_mass w label 0 (by omega), ← window_mass w label 4 (by omega),
    ← window_mass w label 2 (by omega)]
  rw [← integral_add, ← integral_mul, ← integral_mul, ← integral_sub]
  apply integral_congr
  intro s _
  let n := twoLabels (fun i => label s[i.val]!.2)
  change primeCoefficient k (if n = 0 ∨ n = 4 then 0 else if n = 2 then 2 else 1) =
    (6*k-2)*((if n = 0 then 1 else 0)+(if n = 4 then 1 else 0))-
      (3*k-2)*(if n = 2 then 1 else 0)
  by_cases h0 : n = 0 <;> by_cases h4 : n = 4 <;> by_cases h2 : n = 2 <;>
    first | omega | simp [primeCoefficient, h0, h4, h2]

theorem window_score_lower (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 4) (label : ℕ → Bool) :
    (reportedMinimum t : ℝ) ≤ integral (window (weights t))
      (fun s => (windowWeight s : ℝ))
      (fun s => primeCoefficient 1 (row (fun i => label s[i.val]!.2))) := by
  rw [window_primeCoefficient]
  have h := score_minimum_for_every_assignment ht ht'
    (windowLabel label (weights t).zipIdx) (windowLabel_weight _ _)
  rw [score_is_selection_numerator] at h
  norm_num
  have h' : (reportedMinimum t : ℝ) ≤
      4 * ((selectionMass (windowLabel label (weights t).zipIdx) 4 0 : ℝ) +
        selectionMass (windowLabel label (weights t).zipIdx) 0 4) -
        selectionMass (windowLabel label (weights t).zipIdx) 2 2 := by
    exact_mod_cast h
  simpa only [add_comm] using h'


end MarkoffABC
