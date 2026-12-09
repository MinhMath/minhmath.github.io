import MarkoffABC.Appendix
import Mathlib.Tactic
import Mathlib.Data.List.Sublists

namespace MarkoffABC.Appendix

private theorem coefficient_ext {p q : Coefficients}
    (h₁ : p.e1 = q.e1) (h₂ : p.e2 = q.e2) (h₃ : p.e3 = q.e3) (h₄ : p.e4 = q.e4) :
    p = q := by cases p; cases q; simp_all

private theorem coeff_assoc (p q r : Coefficients) : (p.mul q).mul r = p.mul (q.mul r) := by
  apply coefficient_ext <;> simp only [Coefficients.mul] <;> ring

private theorem coeff_comm (p q : Coefficients) : p.mul q = q.mul p := by
  apply coefficient_ext <;> simp only [Coefficients.mul] <;> ring

private theorem coeff_one (p : Coefficients) : p.mul Coefficients.one = p := by
  apply coefficient_ext <;> simp [Coefficients.mul, Coefficients.one]

private theorem coeff_insert (p : Coefficients) (w : Nat) :
    p.insert w = p.mul (Coefficients.one.insert w) := by
  apply coefficient_ext <;> simp [Coefficients.insert, Coefficients.mul, Coefficients.one] <;> ring

private theorem fold_coefficients (weights : List Nat) (p : Coefficients) :
    weights.foldl Coefficients.insert p = p.mul (coefficients weights) := by
  induction weights generalizing p with
  | nil => exact (coeff_one p).symm
  | cons w rest ih =>
    unfold coefficients at ⊢
    simp only [List.foldl_cons]
    rw [ih, ih, coeff_insert p, coeff_assoc]

theorem coefficients_append (xs ys : List Nat) :
    coefficients (xs ++ ys) = (coefficients xs).mul (coefficients ys) := by
  unfold coefficients at ⊢
  rw [List.foldl_append]
  exact fold_coefficients ys _

private theorem coefficients_perm {xs ys : List Nat} (h : xs.Perm ys) :
    coefficients xs = coefficients ys := by
  induction h with
  | nil => rfl
  | cons w _ ih =>
    change coefficients ([w] ++ _) = coefficients ([w] ++ _)
    rw [coefficients_append, coefficients_append, ih]
  | swap w v rest =>
    change coefficients ([v, w] ++ rest) = coefficients ([w, v] ++ rest)
    rw [coefficients_append, coefficients_append]
    change (coefficients ([v] ++ [w])).mul (coefficients rest) =
      (coefficients ([w] ++ [v])).mul (coefficients rest)
    rw [coefficients_append, coefficients_append, coeff_comm (coefficients [v])]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem lift_permutation {α β : Type} (f : α → β) {xs : List α} {ys : List β}
    (h : (xs.map f).Perm ys) : ∃ zs : List α, xs.Perm zs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have hx : xs = [] := by simpa using h.length_eq
    subst xs
    exact ⟨[], .nil, rfl⟩
  | cons y ys ih =>
    have hmem : y ∈ xs.map f := h.mem_iff.mpr (by simp)
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hmem
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hx
    have h₀ : (pre ++ x :: post).Perm (x :: (pre ++ post)) := List.perm_middle
    have h₁ : (f x :: (pre ++ post).map f).Perm (y :: ys) := by
      simpa using (h₀.map f).symm.trans h
    rw [hxy] at h₁
    obtain ⟨rest, hrest, hmap⟩ := ih h₁.cons_inv
    refine ⟨x :: rest, h₀.trans (hrest.cons _), ?_⟩
    simp [hxy, hmap]

private theorem foldl_le_seed {α : Type} (f : Int → α → Int) (xs : List α) (seed : Int)
    (h : ∀ b x, f b x ≤ b) : xs.foldl f seed ≤ seed := by
  induction xs generalizing seed with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (f seed x)).trans (h seed x)

private theorem foldl_le_of_mem {α : Type} (f : Int → α → Int) (xs : List α)
    (seed upper : Int) (x : α) (hx : x ∈ xs) (h : ∀ b y, f b y ≤ b)
    (hupper : ∀ b, f b x ≤ upper) : xs.foldl f seed ≤ upper := by
  induction xs generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (foldl_le_seed f ys _ h).trans (hupper _)
    · exact ih _ hx

private theorem enumeration_le_seed (splits : List (List (Coefficients × Coefficients)))
    (positive negative : Coefficients) (seed : Int) :
    minimumScoreFrom splits positive negative seed ≤ seed := by
  induction splits generalizing positive negative seed with
  | nil => exact min_le_left _ _
  | cons choices rest ih =>
    exact foldl_le_seed _ choices seed (fun bound (a, b) => ih _ _ bound)

def labelWeights (label : Bool) (xs : List (Bool × Nat)) : List Nat :=
  (xs.filter fun b => b.1 == label).map Prod.snd

theorem labelWeights_filter_length (xs : List (Bool × Nat)) :
    (labelWeights true xs).length + (labelWeights false xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨label, weight⟩ := x
    cases label <;> simp [labelWeights] at ih ⊢ <;> omega

private theorem labelWeights_replicate {xs : List (Bool × Nat)} {w n : Nat}
    (h : xs.map Prod.snd = List.replicate n w) (label : Bool) :
    labelWeights label xs = List.replicate (labelWeights label xs).length w := by
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro v hv
  have hv' : v ∈ xs.map Prod.snd := List.mem_map.mpr (by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ⟨x, (List.mem_filter.mp hx).1, rfl⟩)
  exact (List.mem_replicate.mp (h ▸ hv')).2

private theorem labelWeights_append (label : Bool) (xs ys : List (Bool × Nat)) :
    labelWeights label (xs ++ ys) = labelWeights label xs ++ labelWeights label ys := by
  simp only [labelWeights, List.filter_append, List.map_append]

private def expand (groups : List (Nat × Nat)) : List Nat :=
  groups.flatMap fun (w, n) => List.replicate n w

private theorem enumeration_bound (groups : List (Nat × Nat)) (xs : List (Bool × Nat))
    (h : xs.map Prod.snd = expand groups) (p q : Coefficients) (seed : Int) :
    minimumScoreFrom (groups.map fun (w, n) => groupSplits w n) p q seed ≤
      score (p.mul (coefficients (labelWeights true xs)))
        (q.mul (coefficients (labelWeights false xs))) := by
  induction groups generalizing xs p q seed with
  | nil =>
    have hx : xs = [] := by simpa [expand] using h
    subst xs
    simpa only [labelWeights, List.filter_nil, List.map_nil, minimumScoreFrom,
      show coefficients [] = Coefficients.one from rfl, coeff_one] using
      min_le_right seed (score p q)
  | cons group remaining ih =>
    obtain ⟨w, n⟩ := group
    let first := xs.take n
    let rest := xs.drop n
    have hmap : xs.map Prod.snd = List.replicate n w ++ expand remaining := h
    have hfirst : first.map Prod.snd = List.replicate n w := by
      simp [first, List.map_take, hmap]
    have hrest : rest.map Prod.snd = expand remaining := by
      simp [rest, List.map_drop, hmap]
    have hlength : first.length = n := by simpa using congrArg List.length hfirst
    let positive := labelWeights true first
    let negative := labelWeights false first
    have hlen : positive.length + negative.length = n :=
      (labelWeights_filter_length first).trans hlength
    have hpositive : positive = List.replicate positive.length w :=
      labelWeights_replicate hfirst true
    have hnegative : negative = List.replicate (n - positive.length) w := by
      have hlen' : negative.length = n - positive.length := by omega
      calc
        negative = List.replicate negative.length w := labelWeights_replicate hfirst false
        _ = _ := by rw [hlen']
    have hmem : (coefficients positive, coefficients negative) ∈ groupSplits w n := by
      unfold groupSplits
      apply List.mem_map.mpr
      exact ⟨positive.length, List.mem_range.mpr (by omega),
        by rw [← hnegative, ← hpositive]⟩
    have hconcat : first ++ rest = xs := List.take_append_drop _ _
    rw [← hconcat, labelWeights_append, labelWeights_append, coefficients_append,
      coefficients_append, ← coeff_assoc, ← coeff_assoc]
    exact foldl_le_of_mem _ _ seed _ _ hmem
      (fun bound (a, b) => enumeration_le_seed _ _ _ bound)
      (fun bound => ih rest hrest _ _ bound)

private theorem group_permutation (n : Nat) (hn₁ : 1 ≤ n) (hn₄ : n ≤ 4) :
    (weights n).Perm (expand (groups n)) := by
  interval_cases n <;> decide

set_option maxRecDepth 5000 in
/-- The computed minimum applies to every assignment of labels to the ordered weights. -/
theorem score_minimum_for_every_assignment {n : Nat} (hn₁ : 1 ≤ n) (hn₄ : n ≤ 4)
    (labeledWeights : List (Bool × Nat)) (hweights : labeledWeights.map Prod.snd = weights n) :
    (reportedMinimum n : Int) ≤ score (coefficients (labelWeights true labeledWeights))
      (coefficients (labelWeights false labeledWeights)) := by
  have hperm : (labeledWeights.map Prod.snd).Perm (expand (groups n)) :=
    hweights.symm ▸ group_permutation n hn₁ hn₄
  obtain ⟨grouped, hgrouped, hmap⟩ := lift_permutation Prod.snd hperm
  have hh (side : Bool) :
      coefficients (labelWeights side labeledWeights) = coefficients (labelWeights side grouped) :=
    coefficients_perm ((hgrouped.filter _).map Prod.snd)
  rw [hh, hh]
  have h := enumeration_bound (groups n) grouped hmap Coefficients.one Coefficients.one
    (4 * total n)
  rw [coeff_comm Coefficients.one, coeff_comm Coefficients.one, coeff_one, coeff_one] at h
  change minimumScore n ≤ _ at h
  have hh' : minimumScore n = reportedMinimum n := by
    interval_cases n
    · exact minimum_one
    · exact minimum_two
    · exact minimum_three
    · exact minimum_four
  exact hh' ▸ h

/-- Sum of the products of weights of all subsets of size `degree`. The list
enumeration counts selections of positions separately even when weights coincide. -/
def elementary (degree : Nat) (weights : List Nat) : Nat :=
  ((weights.sublistsLen degree).map List.prod).sum

@[simp] theorem elementary_zero (weights : List Nat) : elementary 0 weights = 1 := by
  simp [elementary, List.sublistsLen_zero]

@[simp] theorem elementary_cons (degree weight : Nat) (weights : List Nat) :
    elementary (degree + 1) (weight :: weights) =
      elementary (degree + 1) weights + weight * elementary degree weights := by
  simp [elementary, List.sublistsLen_succ_cons, List.map_map, Function.comp_def,
    List.sum_map_mul_left]

theorem elementary_coefficients (xs : List Nat) :
    (coefficients xs).e1 = elementary 1 xs ∧ (coefficients xs).e2 = elementary 2 xs ∧
    (coefficients xs).e3 = elementary 3 xs ∧ (coefficients xs).e4 = elementary 4 xs := by
  induction xs with
  | nil => decide
  | cons w ws ih =>
    change (coefficients ([w] ++ ws)).e1 = _ ∧
      (coefficients ([w] ++ ws)).e2 = _ ∧
      (coefficients ([w] ++ ws)).e3 = _ ∧
      (coefficients ([w] ++ ws)).e4 = _
    rw [coefficients_append]
    have hw : coefficients [w] = ⟨w, 0, 0, 0⟩ := by
      simp [coefficients, Coefficients.insert, Coefficients.one]
    rw [hw]
    simp only [Coefficients.mul, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    simp only [elementary_cons, elementary_zero]
    norm_num only [Nat.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Total product weight of selections with exactly the indicated numbers
of positions carrying each label. Each recursion has the skip and take terms. -/
def selectionMass : List (Bool × Nat) → Nat → Nat → Nat
  | [], plus, minus => if plus = 0 ∧ minus = 0 then 1 else 0
  | (true, w) :: xs, plus, minus =>
    selectionMass xs plus minus +
      match plus with
      | 0 => 0
      | n + 1 => w * selectionMass xs n minus
  | (false, w) :: xs, plus, minus =>
    selectionMass xs plus minus +
      match minus with
      | 0 => 0
      | n + 1 => w * selectionMass xs plus n

theorem selectionMass_factors (xs : List (Bool × Nat)) (plus minus : Nat) :
    selectionMass xs plus minus =
      elementary plus (labelWeights true xs) * elementary minus (labelWeights false xs) := by
  induction xs generalizing plus minus with
  | nil =>
    cases plus <;> cases minus <;>
      simp [selectionMass, labelWeights, elementary, List.sublistsLen_zero]
  | cons x xs ih =>
    obtain ⟨label, weight⟩ := x
    cases label
    · cases minus <;> simp [selectionMass, labelWeights, ih, elementary_cons,
        Bool.false_eq_true, mul_add, mul_left_comm]
    · cases plus <;> simp [selectionMass, labelWeights, ih, elementary_cons,
        add_mul, mul_assoc]

theorem score_is_selection_numerator (xs : List (Bool × Nat)) :
    score (coefficients (labelWeights true xs)) (coefficients (labelWeights false xs)) =
      4 * ((selectionMass xs 4 0 : Int) + selectionMass xs 0 4) - selectionMass xs 2 2 := by
  have hp := elementary_coefficients (labelWeights true xs)
  have hn := elementary_coefficients (labelWeights false xs)
  simp [selectionMass_factors, score, hp.2.1, hp.2.2.2, hn.2.1, hn.2.2.2]

#print axioms score_minimum_for_every_assignment

end MarkoffABC.Appendix
