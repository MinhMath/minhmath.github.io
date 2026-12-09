import MarkoffABC.Windows

namespace MarkoffABC
open scoped BigOperators
open Appendix

private theorem window_cut_labels (w : List ℕ) (j k : ℕ) :
    labelWeights true (windowLabel (fun i => decide (i<j)) (w.zipIdx k)) = w.take (j-k) ∧
    labelWeights false (windowLabel (fun i => decide (i<j)) (w.zipIdx k)) = w.drop (j-k) := by
  induction w generalizing k with
  | nil => simp [labelWeights, windowLabel]
  | cons a w ih =>
    by_cases hk : k < j
    · have hdiff : j-k = (j-(k+1))+1 := by omega
      rw [hdiff]
      simpa [labelWeights, windowLabel, hk] using And.intro
        (congrArg (List.cons a) (ih (k+1)).1) (ih (k+1)).2
    · have hdiff : j-k = 0 := by omega
      have hdiff' : j-(k+1) = 0 := by omega
      rw [hdiff]
      simpa [labelWeights, windowLabel, hk, hdiff'] using And.intro
        (ih (k+1)).1 (congrArg (List.cons a) (ih (k+1)).2)

/-- Number of tuples, counted with their weights, crossing the cut before j. -/
def windowCut (w : List ℕ) (j : ℕ) : ℕ :=
  (coefficients w).e4 - ((coefficients (w.take j)).e4 + (coefficients (w.drop j)).e4)

def crosses (j : ℕ) (s : List (ℕ × ℕ)) : Prop := s[0]!.2 < j ∧ j ≤ s[3]!.2

instance crossesDecidable (j : ℕ) (s : List (ℕ × ℕ)) : Decidable (crosses j s) :=
  inferInstanceAs (Decidable (s[0]!.2 < j ∧ j ≤ s[3]!.2))

set_option maxHeartbeats 1000000 in
theorem window_cut_mass (w : List ℕ) (j : ℕ) :
    integral (window w) (fun s => (windowWeight s : ℝ))
      (fun s => if crosses j s then 1 else 0) = (windowCut w j : ℝ) := by
  let label := fun i : ℕ => decide (i<j)
  let count := fun s : List (ℕ × ℕ) => twoLabels (fun i => label s[i.val]!.2)
  have hs : ∀ s ∈ window w, (if crosses j s then (1:ℝ) else 0) =
      1 - (if count s = 0 then 1 else 0) - (if count s = 4 then 1 else 0) := by
    intro s hs
    obtain ⟨a,b,c,d,rfl⟩ := window_four (List.mem_sublistsLen.mp hs).2
    have ho := List.pairwise_iff_getElem.mp (window_pairwise hs)
    have hab : a.2 < b.2 := ho 0 1 (by simp) (by simp) (by decide)
    have hbc : b.2 < c.2 := ho 1 2 (by simp) (by simp) (by decide)
    have hcd : c.2 < d.2 := ho 2 3 (by simp) (by simp) (by decide)
    simp only [count, label, crosses, twoLabels]
    norm_num
    by_cases ha : a.2 < j
    · by_cases hd : d.2 < j
      · have hb : b.2 < j := by omega
        have hc : c.2 < j := by omega
        have hn : ¬ j ≤ d.2 := by omega
        norm_num [Bool.toNat, ha, hb, hc, hd, hn]
      · have hy : j ≤ d.2 := by omega
        have ha' : ¬ j ≤ a.2 := by omega
        by_cases hb : b.2 < j <;> by_cases hc : c.2 < j <;>
          norm_num [Bool.toNat, ha, hb, hc, hd, hy, ha']
    · have hb : ¬ b.2 < j := by omega
      have hc : ¬ c.2 < j := by omega
      have hd : ¬ d.2 < j := by omega
      have ha' : j ≤ a.2 := by omega
      have hb' : j ≤ b.2 := by omega
      have hc' : j ≤ c.2 := by omega
      have hd' : j ≤ d.2 := by omega
      norm_num [Bool.toNat, ha, hb, hc, hd, ha', hb', hc', hd']
  have hlabels := window_cut_labels w j 0
  simp only [Nat.sub_zero] at hlabels
  have hcross :
      integral (window w) (fun s => (windowWeight s : ℝ))
        (fun s => if crosses j s then 1 else 0) =
      (coefficients w).e4 - (coefficients (w.drop j)).e4 - (coefficients (w.take j)).e4 := by
    rw [integral_congr _ _ hs, integral_sub, integral_sub, integral_const, mul_one, window_total_real]
    have hzero : integral (window w) (fun s => (windowWeight s : ℝ))
        (fun s => if count s = 0 then 1 else 0) =
        (selectionMass (windowLabel label w.zipIdx) 0 4 : ℝ) := window_mass w label 0 (by omega)
    have hfour : integral (window w) (fun s => (windowWeight s : ℝ))
        (fun s => if count s = 4 then 1 else 0) =
        (selectionMass (windowLabel label w.zipIdx) 4 0 : ℝ) := window_mass w label 4 (by omega)
    rw [hzero, hfour,
      selectionMass_factors, selectionMass_factors, elementary_zero, elementary_zero, one_mul, mul_one,
      show labelWeights true (windowLabel label w.zipIdx) = w.take j from hlabels.1,
      show labelWeights false (windowLabel label w.zipIdx) = w.drop j from hlabels.2,
      ← (elementary_coefficients (w.take j)).2.2.2,
      ← (elementary_coefficients (w.drop j)).2.2.2]
  have hnon := integral_mono (window w) (mass := fun s => (windowWeight s : ℝ))
    (f := fun _ => 0) (g := fun s => if crosses j s then 1 else 0)
    (fun _ _ => by positivity) (fun s _ => by change (0:ℝ) ≤ (if crosses j s then 1 else 0); split_ifs <;> norm_num)
  rw [integral_const, mul_zero, hcross] at hnon
  rw [hcross]
  have hle : (coefficients (w.take j)).e4 + (coefficients (w.drop j)).e4 ≤
      (coefficients w).e4 := by
    have hh : ((coefficients (w.take j)).e4 : ℝ) + (coefficients (w.drop j)).e4 ≤
        (coefficients w).e4 := by linarith only [hnon]
    exact_mod_cast hh
  unfold windowCut
  rw [Nat.cast_sub hle, Nat.cast_add]
  ring

theorem window_span {m : ℕ} (q : ℕ → Point m) (w : List ℕ) (X : ℕ → ℝ)
    (hX : ∀ i < w.length, (q i).x = X (i+1)) :
    integral (window w) (fun s => (windowWeight s : ℝ)) (fun s => span (windowQuad q s)) =
      ∑ j ∈ Finset.range (w.length + 1), (windowCut w j : ℝ) * (X (j+1) - X j) := by
  have hpoint (s : List (ℕ × ℕ)) (hs : s ∈ window w) :
      span (windowQuad q s) = ∑ j ∈ Finset.range (w.length + 1),
        (X (j+1) - X j) * (if crosses j s then 1 else 0) := by
    obtain ⟨a,b,c,d,rfl⟩ := window_four (List.mem_sublistsLen.mp hs).2
    have ha := window_bounds hs a (by simp)
    have hd := window_bounds hs d (by simp)
    have ho := List.pairwise_iff_getElem.mp (window_pairwise hs) 0 3 (by simp) (by simp) (by decide)
    change a.2 < d.2 at ho
    change (q d.2).x - (q a.2).x = _
    rw [hX _ ha, hX _ hd]
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have he : (Finset.range (w.length+1)).filter (fun j => crosses j [a,b,c,d]) =
        Finset.Ico (a.2 + 1) (d.2+1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      change (j < w.length+1 ∧ a.2 < j ∧ j ≤ d.2) ↔ _
      omega
    rw [he, Finset.sum_Ico_sub X (by omega)]
  rw [integral_congr _ _ hpoint, integral_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul, window_cut_mass, mul_comm]

end MarkoffABC
