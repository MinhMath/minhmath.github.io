import MarkoffABC.Arithmetic
import Mathlib.RingTheory.Radical

namespace MarkoffABC

open UniqueFactorizationMonoid

/-- The positive primitive sum obtained from T₁ + T₃ = T₂. -/
theorem primitive_sum {t₁ t₂ t₃ : ℕ} (h₁ : 0 < t₁) (h₃ : 0 < t₃)
    (h : t₁ + t₃ = t₂) :
    ∃ g a b c : ℕ, g = t₁.gcd t₃ ∧ 0 < g ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      t₁ = g * a ∧ t₃ = g * b ∧ t₂ = g * c ∧ a + b = c ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  let g := t₁.gcd t₃
  have hg := Nat.gcd_pos_of_pos_left t₃ h₁
  have ha := Nat.gcd_dvd_left t₁ t₃
  have hb := Nat.gcd_dvd_right t₁ t₃
  let a := t₁ / g
  let b := t₃ / g
  have hga : g * a = t₁ := Nat.mul_div_cancel' ha
  have hgb : g * b = t₃ := Nat.mul_div_cancel' hb
  have ha₀ : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hga
    exact h₁.ne' hga.symm
  have hb₀ : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hgb
    exact h₃.ne' hgb.symm
  have hCoprime : a.Coprime b := Nat.gcd_div_gcd_div_gcd_of_pos_left h₁
  refine ⟨g, a, b, a + b, rfl, hg, ha₀, hb₀, by omega, hga.symm, hgb.symm, ?_, rfl,
    hCoprime, ?_, ?_⟩
  · rw [Nat.mul_add, hga, hgb, h]
  · rw [add_comm]
    exact Nat.coprime_iff_gcd_eq_one.mpr (by simpa only [Nat.gcd_add_self_right] using hCoprime)
  · exact Nat.coprime_iff_gcd_eq_one.mpr (by simpa only [Nat.gcd_add_self_right] using hCoprime.symm)

theorem squarefree_removal {p e n : ℕ} (hp : Prime p) (he : 0 < e)
    (hn : p ^ (4 * e) ∣ n) : p ^ (3 * e) ∣ n / radical n := by
  have hd : radical n ∣ n := radical_dvd_self
  have hpow : p ^ (3 * e + 1) ∣ n := (pow_dvd_pow _ (by omega)).trans hn
  have hprod : p ^ (3 * e + 1) ∣ radical n * (n / radical n) := by
    rwa [Nat.mul_div_cancel' hd]
  exact Squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right squarefree_radical hp hprod

/-- The prime does not divide the gcd if one raw pairing term is a unit at p.
Consequently a p-power dividing another term survives primitive normalization. -/
theorem prime_power_survives {p e g a b : ℕ} (hp : Prime p)
    (hunit : ¬p ∣ g * b) (hterm : p ^ e ∣ g * a) : p ^ e ∣ a :=
  hp.pow_dvd_of_dvd_mul_left _ (fun hg => hunit (hg.mul_right _)) hterm

end MarkoffABC
