import MarkoffABC.Points
import Mathlib.Data.Nat.Factorization.Basic

namespace MarkoffABC.Point

variable {m : ℕ}

def oddSign (p : ℕ) [Fact p.Prime] (base P : Point m) : Bool :=
  decide (primeLabel p P.a P.b = primeLabel p base.a base.b)

def sign (p : ℕ) (base P : Point m) : Bool :=
  if hp : p.Prime then
    if p = 2 then false else
      @oddSign m p ⟨hp⟩ base P
  else false

theorem oddSign_eq_iff {p : ℕ} [Fact p.Prime] (base P Q : Point m)
    (hp : (p : ℤ) ∣ (m : ℤ)) :
    oddSign p base P = oddSign p base Q ↔ primeLabel p P.a P.b = primeLabel p Q.a Q.b := by
  unfold oddSign
  refine ⟨?_, fun h => by rw [h]⟩
  intro h
  have hbase := label_square base.equation base.coprime.2.1 hp
  have hP := label_square P.equation P.coprime.2.1 hp
  have hQ := label_square Q.equation Q.coprime.2.1 hp
  rcases labels_agree_or_opposite hP hbase with hP' | hP'
  · have hh := h.symm.trans (decide_eq_true hP')
    exact hP'.trans ((of_decide_eq_true hh).symm)
  rcases labels_agree_or_opposite hQ hbase with hQ' | hQ'
  · have hh := h.trans (decide_eq_true hQ')
    exact (of_decide_eq_true hh).trans hQ'.symm
  · exact hP'.trans hQ'.symm

theorem sign_translate (base P : Point m) {p : ℕ} (hp : p ∣ m) :
    sign p base P.translate = sign p base P := by
  unfold sign
  split
  · rename_i hprime
    letI : Fact p.Prime := ⟨hprime⟩
    by_cases h2 : p = 2
    · simp [h2]
    · simp only [h2, ↓reduceIte, oddSign, translate]
      simp only [label_translation P.equation P.coprime.2.1 P.coprime.2.2
        (by exact_mod_cast hp)]
  · rfl

theorem sign_reflect_odd (base P : Point m) {p : ℕ} (hprime : p.Prime) (hp : p ∣ m)
    (h2 : p ≠ 2) : sign p base P.reflect = !sign p base P := by
  letI : Fact p.Prime := ⟨hprime⟩
  have hp' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hp
  have hP := label_square P.equation P.coprime.2.1 hp'
  have hbase := label_square base.equation base.coprime.2.1 hp'
  have ht := label_reflection P.equation P.coprime.2.1 P.coprime.2.2 hp'
  have hneq : -primeLabel p base.a base.b ≠ primeLabel p base.a base.b := by
    intro he
    have h0 : (2 : ZMod p) * primeLabel p base.a base.b = 0 := by
      linear_combination -he
    have h2' : (2 : ZMod p) ≠ 0 := by
      change (↑(2 : ℕ) : ZMod p) ≠ 0
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun hd => h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hprime.ne_one)
    have h0' := (mul_eq_zero.mp h0).resolve_left h2'
    rw [h0'] at hbase
    simp at hbase
  simp only [sign, hprime, h2, ↓reduceDIte, ↓reduceIte, oddSign, reflect, ht]
  rcases labels_agree_or_opposite hP hbase with h | h
  · simp [h, hneq]
  · simp [h, hneq]

theorem determinant_toInt (P Q : Point m) (hm : 1 < m) (h : P.x < Q.x) :
    (P.determinant Q : ℤ) = Q.a * P.b - P.a * Q.b := by
  have hd := (P.determinant_pos_and_bound Q hm h).1
  change 0 < (det (P.a, P.b) (Q.a, Q.b)).toNat at hd
  unfold determinant
  rw [Int.toNat_of_nonneg (by omega)]
  unfold det
  ring

theorem determinant_prime_divisibilities (base P Q : Point m) {p : ℕ}
    (hm : 1 < m) (hPQ : P.x < Q.x) (hp : p ∈ m.primeFactors) :
    (sign p base P = sign p base Q → p ^ (2 * m.factorization p) ∣ P.determinant Q) ∧
    (sign p base P ≠ sign p base Q → ¬ p ∣ P.determinant Q) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨hprime⟩
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  have hpow : (p : ℤ) ^ m.factorization p ∣ (m : ℤ) := by
    exact_mod_cast Nat.ordProj_dvd m p
  have hdet := P.determinant_toInt Q hm hPQ
  by_cases h2 : p = 2
  · subst p
    obtain ⟨hPa, hPb, hm4⟩ := positive_even_maximum P.equation P.a_pos P.b_pos
      (by positivity) hpm'
    obtain ⟨hQa, hQb, _⟩ := positive_even_maximum Q.equation Q.a_pos Q.b_pos
      (by positivity) hpm'
    have hle : m.factorization 2 ≤ 1 := by
      by_contra! hh
      have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (n := m) (by omega)).mpr
        (show 2 ≤ m.factorization 2 by omega)
      have hi : (4 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
      rw [Int.dvd_iff_emod_eq_zero, hm4] at hi
      contradiction
    have he : m.factorization 2 = 1 := by
      have he' := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hpm
      omega
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [he]
      norm_num
      have h4 : (4 : ℤ) ∣ (P.determinant Q : ℤ) := hdet.symm ▸ even_label hPa hPb hQa hQb
      exact_mod_cast h4
    · exact (h (by simp [sign, Nat.prime_two])).elim
  · simp only [sign, hprime, h2, ↓reduceDIte, ↓reduceIte]
    refine ⟨fun h => ?_, fun h hd => h ?_⟩
    · have hh := label_matching_full_power P.equation Q.equation P.coprime.2.1
          Q.coprime.2.1 P.coprime.2.2 h2 hpm' hpow ((oddSign_eq_iff base P Q hpm').mp h)
      rw [← hdet, ← pow_mul, Nat.mul_comm] at hh
      exact_mod_cast hh
    · apply (oddSign_eq_iff base P Q hpm').mpr
      apply (label_iff_prime_dvd P.coprime.2.1 Q.coprime.2.1 hpm').mpr
      rw [← hdet]
      exact_mod_cast hd

end MarkoffABC.Point
