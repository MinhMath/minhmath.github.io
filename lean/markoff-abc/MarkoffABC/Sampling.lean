import MarkoffABC.Averaging
import MarkoffABC.Endpoints
import MarkoffABC.Selections

namespace MarkoffABC
open scoped BigOperators

/-- A finite integral with respect to a list of nonnegative masses. -/
noncomputable def integral {α : Type*} (xs : List α) (mass f : α → ℝ) : ℝ :=
  (xs.map fun a => mass a * f a).sum

theorem integral_congr {α : Type*} (xs : List α) (mass : α → ℝ) {f g : α → ℝ}
    (h : ∀ a ∈ xs, f a = g a) : integral xs mass f = integral xs mass g := by
  unfold integral
  congr 1
  exact List.map_congr_left (fun a ha => by rw [h a ha])

theorem integral_mono {α : Type*} (xs : List α) {mass f g : α → ℝ}
    (hm : ∀ a ∈ xs, 0 ≤ mass a) (hf : ∀ a ∈ xs, f a ≤ g a) :
    integral xs mass f ≤ integral xs mass g := by
  induction xs with
  | nil => simp [integral]
  | cons a xs ih =>
    simp only [integral, List.map_cons, List.sum_cons]
    apply add_le_add (mul_le_mul_of_nonneg_left (hf a (by simp)) (hm a (by simp)))
    exact ih (fun b hb => hm b (by simp [hb])) (fun b hb => hf b (by simp [hb]))

theorem integral_const {α : Type*} (xs : List α) (mass : α → ℝ) (c : ℝ) :
    integral xs mass (fun _ => c) = (xs.map mass).sum * c := by
  exact List.sum_map_mul_right xs mass c

theorem integral_add {α : Type*} (xs : List α) (mass f g : α → ℝ) :
    integral xs mass (fun a => f a + g a) = integral xs mass f + integral xs mass g := by
  simp only [integral, mul_add, List.sum_map_add]

theorem integral_sub {α : Type*} (xs : List α) (mass f g : α → ℝ) :
    integral xs mass (fun a => f a - g a) = integral xs mass f - integral xs mass g := by
  induction xs with
  | nil => simp [integral]
  | cons a xs ih =>
    simp only [integral, List.map_cons, List.sum_cons] at *
    rw [ih]
    ring

theorem integral_mul {α : Type*} (xs : List α) (mass f : α → ℝ) (c : ℝ) :
    integral xs mass (fun a => c * f a) = c * integral xs mass f := by
  simp only [integral, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left (fun a _ => by ring)

theorem integral_finset_sum {α β : Type*} (xs : List α) (mass : α → ℝ)
    (s : Finset β) (f : β → α → ℝ) :
    integral xs mass (fun a => ∑ b ∈ s, f b a) = ∑ b ∈ s, integral xs mass (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.sum_empty, integral_const]
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb, integral_add, ih]

noncomputable def primeCoefficient (k : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 6 * k - 2 else if r = 2 then -(3 * k - 2) else 0

noncomputable def primeScore {m : ℕ} (k : ℝ) (base : Point m) (q : Fin 4 → Point m) : ℝ :=
  ∑ p ∈ m.primeFactors, primeLogWeight m p * primeCoefficient k (pointRow base q p)

noncomputable def span {m : ℕ} (q : Fin 4 → Point m) : ℝ := (q 3).x - (q 0).x

theorem primeScore_eq {m : ℕ} (k : ℝ) (base : Point m) (q : Fin 4 → Point m) :
    primeScore k base q = (6 * k - 2) * rowLogWeight base q 0 -
      (3 * k - 2) * rowLogWeight base q 2 := by
  simp only [primeScore, rowLogWeight, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold primeCoefficient
  split_ifs <;> first | omega | ring

theorem fourPointScore_eq {m : ℕ} (k : ℝ) (base : Point m) (q : Fin 4 → Point m) :
    fourPointScore k base q = primeScore k base q - (4 * k - 2) * span q := by
  rw [primeScore_eq]
  rfl

theorem primeLogWeight_nonneg {m p : ℕ} (hp : p ∈ m.primeFactors) :
    0 ≤ primeLogWeight m p := by
  have h := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h)
  unfold primeLogWeight
  positivity

theorem primeLogWeight_sum (m : ℕ) :
    (∑ p ∈ m.primeFactors, primeLogWeight m p) = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rfl

theorem primeScore_perturbation {m : ℕ} (base : Point m) (q : Fin 4 → Point m)
    {ε : ℝ} (he : 0 ≤ ε) :
    primeScore 1 base q - 3 * ε * Real.log m ≤ primeScore (1 + ε) base q := by
  rw [primeScore_eq, primeScore_eq]
  have h0 := row_weight_nonnegative base q 0
  have h2 : rowLogWeight base q 2 ≤ Real.log m := by
    linarith [row_weights_sum base q, row_weight_nonnegative base q 1]
  nlinarith only [mul_nonneg he h0, mul_nonneg he (sub_nonneg.mpr h2)]

theorem integral_abc {m : ℕ} {k K : ℝ} {α : Type*}
    (hm : 1 < m) (hk : 1 ≤ k) (habc : ABCWithConstant k K) (base : Point m)
    (xs : List α) (mass : α → ℝ) (q : α → Fin 4 → Point m)
    (hw : ∀ a ∈ xs, 0 ≤ mass a)
    (horder : ∀ a ∈ xs, StrictMono (fun i => (q a i).x)) :
    integral xs mass (fun a => primeScore k base (q a)) -
       (4 * k - 2) * integral xs mass (fun a => span (q a)) ≤
       (xs.map mass).sum * Real.log K := by
  rw [← integral_mul, ← integral_sub, ← integral_const]
  apply integral_mono xs hw
  intro a ha
  rw [← fourPointScore_eq]
  exact fourPointScore_le_logK hm hk habc base (q a) (horder a ha)

theorem integral_prime_lower {m : ℕ} {k lower : ℝ} {α : Type*}
    (base : Point m) (xs : List α) (mass : α → ℝ) (q : α → Fin 4 → Point m)
    (h : ∀ p ∈ m.primeFactors,
      lower ≤ integral xs mass (fun a => primeCoefficient k (pointRow base (q a) p))) :
    lower * Real.log m ≤ integral xs mass (fun a => primeScore k base (q a)) := by
  rw [← primeLogWeight_sum, Finset.mul_sum]
  unfold primeScore
  rw [integral_finset_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [integral_mul, mul_comm lower]
  exact mul_le_mul_of_nonneg_left (h p hp) (primeLogWeight_nonneg hp)

theorem integral_perturbed_abc {m : ℕ} {K ε : ℝ} {α : Type*}
    (hm : 1 < m) (he : 0 ≤ ε) (habc : ABCWithConstant (1 + ε) K) (base : Point m)
    (xs : List α) (mass : α → ℝ) (q : α → Fin 4 → Point m)
    (hw : ∀ a ∈ xs, 0 ≤ mass a)
    (horder : ∀ a ∈ xs, StrictMono (fun i => (q a i).x)) :
    integral xs mass (fun a => primeScore 1 base (q a)) -
        (xs.map mass).sum * (3 * ε * Real.log m) -
      (4 * (1 + ε) - 2) * integral xs mass (fun a => span (q a)) ≤
        (xs.map mass).sum * Real.log K := by
  have hi := integral_mono xs hw (fun a _ => primeScore_perturbation base (q a) he)
  rw [integral_sub, integral_const] at hi
  exact (sub_le_sub_right hi _).trans (integral_abc hm (by linarith) habc base xs mass q hw horder)

theorem row_permute (labels : Fin 4 → Bool) (e : Equiv.Perm (Fin 4)) :
    row (labels ∘ e) = row labels := by
  have count (f : Fin 4 → Bool) : twoLabels f = ∑ i : Fin 4, (f i).toNat := by
    simp [twoLabels, Fin.sum_univ_four, add_assoc]
  unfold row
  simp only [count]
  have h := Fintype.sum_equiv e (fun i => (labels (e i)).toNat)
    (fun i => (labels i).toNat) (fun _ => rfl)
  exact congrArg (fun n : ℕ => if n = 0 ∨ n = 4 then 0 else if n = 2 then 2 else 1) h

theorem scoreAtOne_cast (labels : Fin 4 → Bool) :
    (scoreAtOne labels : ℝ) = primeCoefficient 1 (row labels) := by
  unfold scoreAtOne primeCoefficient
  split_ifs <;> norm_num

/-- Sort arbitrary distinct coordinates while retaining their indices. -/
noncomputable def sorting {n : ℕ} (f : Fin n → ℝ) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) := by
  classical
  let u := Finset.univ.image f
  have hu : u.card = n := by simp [u, Finset.card_image_of_injective _ hf]
  let e : Fin n ≃ u := Equiv.ofBijective
    (fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b hab => hf (congrArg Subtype.val hab), by
      rintro ⟨x, hx⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩⟩
  exact (u.orderIsoOfFin hu).toEquiv.trans e.symm

theorem sorted_sorting {n : ℕ} (f : Fin n → ℝ) (hf : Function.Injective f) :
    StrictMono (f ∘ sorting f hf) := by
  classical
  have h (i : Fin n) : f (sorting f hf i) =
      (Finset.univ.image f).orderEmbOfFin
        (by simp [Finset.card_image_of_injective _ hf]) i := by
    unfold sorting
    simp only [Equiv.trans_apply, ← Finset.coe_orderIsoOfFin_apply]
    let e : Fin n ≃ (Finset.univ.image f) := Equiv.ofBijective
      (fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun a b hab => hf (congrArg Subtype.val hab), by
        rintro ⟨x, hx⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        exact ⟨i, Subtype.ext hi⟩⟩
    change (e (e.symm _)).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  intro i j hij
  simpa only [Function.comp_apply, h] using
    ((Finset.univ.image f).orderEmbOfFin
      (by simp [Finset.card_image_of_injective _ hf])).strictMono hij

end MarkoffABC
