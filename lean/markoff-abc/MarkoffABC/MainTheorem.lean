import MarkoffABC.Uniform
import MarkoffABC.Eventual

namespace MarkoffABC

/-- The two assertions of the main theorem of
*A uniform bound for Markoff multiplicity under the abc conjecture*. -/
theorem markoff_multiplicity_under_abc :
    (∀ k K : ℝ, 1 < k → k < 4/3 → ABCWithConstant k K →
      ∃ B : ℕ, ∀ m : ℕ, multiplicity m ≤ B) ∧
    (∀ K : ℝ, ABCWithConstant (1+1/100000000) K →
      ∀ m : ℕ, (3*K)^(200000:ℕ) < (m:ℝ) → multiplicity m ≤ 499) :=
  ⟨fun _ _ hk hk' habc => uniform_bound hk hk' habc,
    fun _ habc _ hm => eventual_bound habc hm.le⟩

#print axioms MarkoffABC.markoff_multiplicity_under_abc

end MarkoffABC
