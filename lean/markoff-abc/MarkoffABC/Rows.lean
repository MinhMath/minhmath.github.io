import MarkoffABC.Statements
import Mathlib.Data.Nat.Factorization.Basic

namespace MarkoffABC

open UniqueFactorizationMonoid
open scoped BigOperators

def twoLabels (signs : Fin 4 → Bool) : ℕ :=
  (signs 0).toNat + (signs 1).toNat + (signs 2).toNat + (signs 3).toNat

def row (signs : Fin 4 → Bool) : ℕ :=
  let k := twoLabels signs
  if k = 0 ∨ k = 4 then 0 else if k = 2 then 2 else 1

/-- The three pairings in Plücker order: 12|34, 13|24, 14|23. -/
def pairings (i : Fin 3) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  ![((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))] i

def pairAgrees (signs : Fin 4 → Bool) (pair : Fin 4 × Fin 4) : Prop :=
  signs pair.1 = signs pair.2

def term (d : Fin 4 → Fin 4 → ℕ) (i : Fin 3) : ℕ :=
  let pairing := pairings i
  d pairing.1.1 pairing.1.2 * d pairing.2.1 pairing.2.2

theorem row_cases (signs : Fin 4 → Bool) :
    row signs = 0 ∨ row signs = 1 ∨ row signs = 2 := by dsimp [row]; split_ifs <;> omega

theorem matching_pattern (signs : Fin 4 → Bool) :
    (row signs = 0 → ∀ i, pairAgrees signs (pairings i).1 ∧ pairAgrees signs (pairings i).2) ∧
    (row signs = 1 → ∀ i, pairAgrees signs (pairings i).1 ∨ pairAgrees signs (pairings i).2) ∧
    (row signs = 2 →
      ∃ i j, pairAgrees signs (pairings i).1 ∧ pairAgrees signs (pairings i).2 ∧
        ¬ pairAgrees signs (pairings j).1 ∧ ¬ pairAgrees signs (pairings j).2) := by
  let vector (a b c d : Bool) : Fin 4 → Bool := ![a, b, c, d]
  have all :
      ∀ a b c d : Bool,
        let s := vector a b c d
        (row s = 0 → ∀ i, pairAgrees s (pairings i).1 ∧ pairAgrees s (pairings i).2) ∧
        (row s = 1 → ∀ i, pairAgrees s (pairings i).1 ∨ pairAgrees s (pairings i).2) ∧
        (row s = 2 →
          ∃ i j, pairAgrees s (pairings i).1 ∧ pairAgrees s (pairings i).2 ∧
            ¬ pairAgrees s (pairings j).1 ∧ ¬ pairAgrees s (pairings j).2) := by
    dsimp [pairAgrees]
    decide
  have hv : vector (signs 0) (signs 1) (signs 2) (signs 3) = signs := by
    funext i
    fin_cases i <;> rfl
  simpa only [hv] using all (signs 0) (signs 1) (signs 2) (signs 3)

/-- From the two divisibility alternatives for one prime and the normalized
pairings, recover the complete divisibility table for that prime. -/
theorem row_divisibility (signs : Fin 4 → Bool) (d : Fin 4 → Fin 4 → ℕ)
    (p e g : ℕ) (t : Fin 3 → ℕ) (hp : Prime p) (he : 0 < e)
    (hd : ∀ i j, i < j →
      (signs i = signs j → p ^ (2 * e) ∣ d i j) ∧
      (signs i ≠ signs j → ¬ p ∣ d i j))
    (hg : g = (term d 0).gcd (term d 2)) (hti : ∀ i, term d i = g * t i) :
    (row signs = 0 → p ^ (4 * e) ∣ g) ∧
    (row signs = 1 → p ^ (2 * e) ∣ g) ∧
    (row signs = 2 →
      p ^ (3 * e) ∣ (t 0 * t 1 * t 2) / radical (t 0 * t 1 * t 2)) := by
  have hs := matching_pattern signs
  have hordered (i : Fin 3) :
      (pairings i).1.1 < (pairings i).1.2 ∧ (pairings i).2.1 < (pairings i).2.2 := by
    revert i
    decide
  have hleft (i : Fin 3) := hd (pairings i).1.1 (pairings i).1.2 (hordered i).1
  have hright (i : Fin 3) := hd (pairings i).2.1 (pairings i).2.2 (hordered i).2
  have hboth (i : Fin 3) (hl : pairAgrees signs (pairings i).1)
      (hr : pairAgrees signs (pairings i).2) : p ^ (4 * e) ∣ term d i := by
    unfold term
    rw [show 4 * e = 2 * e + 2 * e by omega, pow_add]
    exact mul_dvd_mul ((hleft i).1 hl) ((hright i).1 hr)
  have hone (i : Fin 3)
      (h : pairAgrees signs (pairings i).1 ∨ pairAgrees signs (pairings i).2) :
      p ^ (2 * e) ∣ term d i := by
    rcases h with h | h
    · exact ((hleft i).1 h).mul_right _
    · exact ((hright i).1 h).mul_left _
  have hnone (i : Fin 3)
      (hl : ¬ pairAgrees signs (pairings i).1) (hr : ¬ pairAgrees signs (pairings i).2) :
      ¬ p ∣ term d i :=
    fun hd => (hright i).2 hr ((hp.dvd_or_dvd hd).resolve_left ((hleft i).2 hl))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hg]
    exact Nat.dvd_gcd (hboth 0 (hs.1 h 0).1 (hs.1 h 0).2)
      (hboth 2 (hs.1 h 2).1 (hs.1 h 2).2)
  · rw [hg]
    exact Nat.dvd_gcd (hone 0 (hs.2.1 h 0)) (hone 2 (hs.2.1 h 2))
  · obtain ⟨i, j, hi₁, hi₂, hj₁, hj₂⟩ := hs.2.2 h
    have hi := hboth i hi₁ hi₂
    have hj := hnone j hj₁ hj₂
    rw [hti i] at hi
    rw [hti j] at hj
    have hsurvives := prime_power_survives hp hj hi
    apply squarefree_removal hp he
    fin_cases i
    · exact (hsurvives.mul_right (t 1)).mul_right (t 2)
    · exact (hsurvives.mul_left (t 0)).mul_right (t 2)
    · exact hsurvives.mul_left (t 0 * t 1)

theorem log_ge_factorization_weights {n : ℕ} (hn : 0 < n) (primes : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ primes, p.Prime) (hdiv : ∀ p ∈ primes, p ^ e p ∣ n) :
    (∑ p ∈ primes, (e p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  let union := primes ∪ n.factorization.support
  have h₁ : primes ⊆ union := Finset.subset_union_left
  have h₂ : n.factorization.support ⊆ union := Finset.subset_union_right
  have hsum :
      (∑ p ∈ union, (n.factorization p : ℝ) * Real.log p) =
        (∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * Real.log p) := by
    symm
    apply Finset.sum_subset h₂
    intro p _ hpn
    rw [Finsupp.notMem_support_iff.mp hpn, Nat.cast_zero, zero_mul]
  rw [← hsum]
  calc
    (∑ p ∈ primes, (e p : ℝ) * Real.log p) ≤
        ∑ p ∈ primes, (n.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum
      intro p hp'
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hp p hp').one_lt.le)
      have hd := ((hp p hp').pow_dvd_iff_le_factorization hn.ne').mp (hdiv p hp')
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hlog
    _ ≤ ∑ p ∈ union, (n.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg h₁
      intro p _ _
      by_cases hf : n.factorization p = 0
      · simp [hf]
      · have hprime := Nat.prime_of_mem_primeFactors
          (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hf)
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
        positivity

end MarkoffABC
