import MarkoffABC.Bounds
import MarkoffABC.Primitive
import MarkoffABC.Appendix
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

namespace MarkoffABC

open UniqueFactorizationMonoid

def representations (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)).filter fun (a, b) =>
    a ≤ b ∧ a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m

def multiplicity (m : ℕ) : ℕ := (representations m).card

theorem mem_representations {m a b : ℕ} :
    (a, b) ∈ representations m ↔
      1 ≤ a ∧ a ≤ b ∧ b ≤ m ∧ Markoff (a : ℤ) (b : ℤ) (m : ℤ) := by
  simp only [representations, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Markoff]
  have hcast : (a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m) ↔
      ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (m : ℤ) ^ 2 = 3 * (a : ℤ) * (b : ℤ) * (m : ℤ)) := by
    exact_mod_cast Iff.rfl
  rw [← hcast]
  omega

theorem multiplicity_le_sqrt (m : ℕ) : multiplicity m ≤ m.sqrt := by
  have h := Finset.card_le_card_of_injOn Prod.fst
      (s := representations m) (t := Finset.Icc 1 m.sqrt) ?_ ?_
  · simpa [multiplicity] using h
  · rintro ⟨a, b⟩ hp
    have ⟨ha, hab, hbm, hm⟩ := mem_representations.mp (show (a, b) ∈ representations m from hp)
    have hbound := (sorted_product hm (by omega) (by omega) (by omega)).2
    exact Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt'.mpr (by exact_mod_cast hbound)⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
    change a = a' at heq
    subst a'
    have ⟨ha, hab, hbm, hm⟩ := mem_representations.mp (show (a, b) ∈ representations m from hp)
    have ⟨_, _, hbm', hm'⟩ := mem_representations.mp (show (a, b') ∈ representations m from hp')
    have he := sorted_second_unique hm hm' (by omega) (by omega) (by omega) (by omega)
    congr 1
    exact_mod_cast he

/-- The rational abc inequality at one exponent, with its constant specified. -/
def ABCWithConstant (k K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ k

theorem abc_log_bound {k K : ℝ} {a b c : ℕ} (habc : ABCWithConstant k K)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b = c)
    (hAB : a.Coprime b) (hAC : a.Coprime c) (hBC : b.Coprime c) :
    logRatio k c ((radical (a * b * c) : ℕ) : ℝ) ≤ Real.log K := by
  have hK : 0 < K := zero_lt_one.trans_le habc.1
  have hr' : 0 < radical (a * b * c) := Nat.pos_of_ne_zero radical_ne_zero
  have hr : 0 < ((radical (a * b * c) : ℕ) : ℝ) := by exact_mod_cast hr'
  have h := Real.log_le_log (show 0 < (c : ℝ) by exact_mod_cast hc)
    (habc.2 a b c ha hb hc hsum hAB hAC hBC)
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at h
  unfold logRatio
  linarith

noncomputable def appendixScore : ℝ :=
  Appendix.weightedScoreNumerator / ((Appendix.mixtureWeight : ℝ) * Appendix.denominator)

noncomputable def appendixGap : ℝ :=
  Appendix.weightedMaxNumerator / ((Appendix.mixtureWeight : ℝ) * Appendix.denominator)

theorem appendix_margin_real :
    1 / 200000 < appendixScore - 3 / 100000000 - (1 + 2 / 100000000) * appendixGap ∧
      (1 + 2 / 100000000) * appendixGap < 1 := by
  have hW : 0 < Appendix.mixtureWeight := by decide
  have hB : 0 < Appendix.denominator := by decide
  have hD : 0 < (Appendix.mixtureWeight : ℝ) * Appendix.denominator := by
    exact mul_pos (by exact_mod_cast hW) (by exact_mod_cast hB)
  have h₁ : (100000000 : ℝ) * Appendix.weightedScoreNumerator >
      503 * Appendix.mixtureWeight * Appendix.denominator +
        100000002 * Appendix.weightedMaxNumerator := by
    exact_mod_cast Appendix.margin_exact.1
  have h₂ : (100000002 : ℝ) * Appendix.weightedMaxNumerator <
      100000000 * Appendix.mixtureWeight * Appendix.denominator := by
    exact_mod_cast Appendix.margin_exact.2
  unfold appendixScore appendixGap
  constructor <;> field_simp [hD.ne'] <;> nlinarith only [h₁, h₂]

/-- The final implication of the 499 argument. The mean bounds are the inputs
from averaging over the selected quadruples. -/
theorem eventual_bound_from_mean {m K L mean : ℝ}
    (hm : 1 < m) (hK : 1 ≤ K) (hL : L < Real.log (3 * m))
    (hLower : (appendixScore - 3 / 100000000) * Real.log m -
      (1 + 2 / 100000000) * appendixGap * L ≤ mean)
    (hUpper : mean ≤ Real.log K) :
    m < (3 * K) ^ (200000 : ℕ) := by
  have hg : 0 ≤ (1 + 2 / 100000000) * appendixGap := by unfold appendixGap; positivity
  exact eventual_threshold hm (zero_lt_one.trans_le hK) hL hg
    appendix_margin_real.1 appendix_margin_real.2 hLower hUpper

#print axioms multiplicity_le_sqrt
#print axioms abc_log_bound
#print axioms eventual_bound_from_mean

end MarkoffABC
