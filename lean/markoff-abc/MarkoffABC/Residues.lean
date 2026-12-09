import MarkoffABC.Arithmetic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace MarkoffABC

open Int

theorem Markoff.coprime {a b c : ℤ} (h : Markoff a b c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨hba, hbc, hac⟩ := this h.swap hb ha (by omega)
    exact ⟨hba.symm, hac, hbc⟩
  by_cases hbc : b ≤ c
  · exact sorted_coprime h ha hab hbc
  by_cases hac : a ≤ c
  · obtain ⟨hac', hab', hcb'⟩ := sorted_coprime h.swap.rotate ha hac (by omega)
    exact ⟨hab', hac', hcb'.symm⟩
  · obtain ⟨hca', hcb', hab'⟩ := sorted_coprime h.rotate.rotate hc (by omega) hab
    exact ⟨hab', hca'.symm, hcb'.symm⟩

private theorem cast_coprime_ne_zero {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (h : IsCoprime x y) (hy : (y : ZMod p) = 0) : (x : ZMod p) ≠ 0 := by
  obtain ⟨u, v, hsum⟩ := h
  intro hx
  have hh := congrArg (fun z : ℤ => (z : ZMod p)) hsum
  push_cast at hh
  simp [hx, hy] at hh

private theorem cast_markoff {p : ℕ} {a b m : ℤ} (h : Markoff a b m) :
    Markoff (a : ZMod p) (b : ZMod p) (m : ZMod p) := by
  have H := congrArg (fun z : ℤ => (z : ZMod p)) h
  unfold Markoff at h ⊢
  push_cast at H
  exact H

def primeLabel (p : ℕ) [Fact p.Prime] (a b : ℤ) : ZMod p := (b : ZMod p) / (a : ZMod p)

theorem label_square {p : ℕ} [Fact p.Prime] {a b m : ℤ}
    (h : Markoff a b m) (hc : IsCoprime a m) (hp : (p : ℤ) ∣ m) :
    primeLabel p a b ^ 2 = -1 := by
  have hm : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hp
  have ha := cast_coprime_ne_zero hc hm
  have h' : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    simpa [Markoff, hm] using (cast_markoff (p := p) h)
  unfold primeLabel
  rw [div_pow, div_eq_iff (pow_ne_zero _ ha)]
  linear_combination h'

theorem labels_agree_or_opposite {p : ℕ} [Fact p.Prime] {u v : ZMod p}
    (hu : u ^ 2 = -1) (hv : v ^ 2 = -1) : u = v ∨ u = -v :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hv.symm)

theorem label_reflection {p : ℕ} [Fact p.Prime] {a b m : ℤ}
    (h : Markoff a b m) (ha : IsCoprime a m) (hb : IsCoprime b m)
    (hp : (p : ℤ) ∣ m) :
    primeLabel p b a = -primeLabel p a b := by
  have hm : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hp
  have h₁ := cast_coprime_ne_zero ha hm
  have h₂ := cast_coprime_ne_zero hb hm
  have hh := label_square h ha hp
  unfold primeLabel at *
  rw [div_pow, div_eq_iff (pow_ne_zero _ h₁)] at hh
  rw [← neg_div, div_eq_div_iff h₂ h₁]
  linear_combination hh

theorem label_translation {p : ℕ} [Fact p.Prime] {a b m : ℤ}
    (h : Markoff a b m) (ha : IsCoprime a m) (hb : IsCoprime b m)
    (hp : (p : ℤ) ∣ m) :
    primeLabel p b (3 * m * b - a) = primeLabel p a b := by
  have hm : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hp
  have hh := label_reflection h ha hb hp
  unfold primeLabel at *
  push_cast
  simp only [hm, mul_zero, zero_mul, zero_sub, neg_div, hh, neg_neg]

theorem label_iff_prime_dvd {p : ℕ} [Fact p.Prime] {a b a' b' m : ℤ}
    (ha : IsCoprime a m) (ha' : IsCoprime a' m) (hp : (p : ℤ) ∣ m) :
    primeLabel p a b = primeLabel p a' b' ↔ (p : ℤ) ∣ a' * b - a * b' := by
  have hm : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [primeLabel, primeLabel, div_eq_div_iff (cast_coprime_ne_zero ha hm)
    (cast_coprime_ne_zero ha' hm), sub_eq_zero, mul_comm (a' : ZMod p) (b : ZMod p)]
  rw [mul_comm (a : ZMod p) (b' : ZMod p)]

theorem label_matching_full_power {p e : ℕ} [Fact p.Prime] {a b a' b' m : ℤ}
    (h : Markoff a b m) (h' : Markoff a' b' m)
    (ha : IsCoprime a m) (ha' : IsCoprime a' m) (hb : IsCoprime b m)
    (hodd : p ≠ 2) (hp : (p : ℤ) ∣ m) (hm : (p : ℤ) ^ e ∣ m)
    (hlabel : primeLabel p a b = primeLabel p a' b') :
    ((p : ℤ) ^ e) ^ 2 ∣ a' * b - a * b' := by
  apply matching_prime_power (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)) h h' hm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hzero : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hp
  have hmatch := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
    ((label_iff_prime_dvd ha ha' hp).1 hlabel)
  push_cast at hmatch
  simp only [hzero, mul_zero, zero_mul, sub_zero]
  rw [← sub_eq_zero.mp hmatch, ← two_mul]
  refine mul_ne_zero ?_ (mul_ne_zero (cast_coprime_ne_zero ha' hzero)
    (cast_coprime_ne_zero hb hzero))
  have hpPrime : p.Prime := Fact.out
  change (↑(2 : ℕ) : ZMod p) ≠ 0
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact
    (show ¬p ∣ (2 : ℕ) from fun hd => hodd ((Nat.dvd_prime Nat.prime_two).mp hd
      |>.resolve_left hpPrime.ne_one))

theorem prime_divisor_one_mod_four {p : ℕ} [Fact p.Prime] {a b m : ℤ}
    (h : Markoff a b m) (ha : IsCoprime a m) (hp : (p : ℤ) ∣ m) (hne : p ≠ 2) :
    p % 4 = 1 := by
  have h₁ := ZMod.mod_four_ne_three_of_sq_eq_neg_one (label_square h ha hp)
  have hp' : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp'.odd_of_ne_two hne
  omega

theorem odd_coordinate_one_mod_four {a b m : ℤ} (h : Markoff a b m)
    (ha : IsCoprime a m) (hm : 0 < m) (hmOdd : Odd m) : m % 4 = 1 := by
  have arithmetic (n : ℕ) (hn : 0 < n)
      (hp : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) : n % 4 = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · simp [h1]
      obtain ⟨p, hprime, hdiv⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hdiv
      have hk : 0 < k := by
        by_contra! hz
        have : k = 0 := by omega
        simp [this] at hn
      have hlt : k < p * k := by
        have hp2 := hprime.two_le
        nlinarith [mul_pos (show 0 < p - 1 by omega) hk]
      have hmod := ih k hlt hk (fun q hq hqk => hp q hq (hqk.trans (dvd_mul_left k p)))
      rw [Nat.mul_mod, hmod, hp p hprime (dvd_mul_right p k)]
  have hm' : 0 < m.toNat := by omega
  have hcast : (m.toNat : ℤ) = m := by omega
  have hmod := arithmetic m.toNat hm' (fun p hprime hdiv => by
    haveI : Fact p.Prime := ⟨hprime⟩
    have hp : (p : ℤ) ∣ m := hcast ▸ (Int.natCast_dvd_natCast.mpr hdiv)
    refine prime_divisor_one_mod_four h ha hp ?_
    rintro rfl
    obtain ⟨k, hk⟩ := hmOdd
    obtain ⟨d, hd⟩ := hp
    omega)
  omega

theorem even_label {a b a' b' : ℤ} (ha : a % 4 = 1) (hb : b % 4 = 1)
    (ha' : a' % 4 = 1) (hb' : b' % 4 = 1) :
    (4 : ℤ) ∣ a' * b - a * b' := by
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod a' b,
    Int.mul_emod a b', ha, hb, ha', hb']
  decide

theorem positive_even_maximum {a b m : ℤ} (h : Markoff a b m)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (he : (2 : ℤ) ∣ m) :
    a % 4 = 1 ∧ b % 4 = 1 ∧ m % 4 = 2 := by
  obtain ⟨hab, ham, hbm⟩ := h.coprime ha hb hm
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzero : (m : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).2 he
  have hao : Odd a := by
    have hnd := cast_coprime_ne_zero ham hzero
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] at hnd
    exact ⟨a / 2, by omega⟩
  have hbo : Odd b := by
    have hnd := cast_coprime_ne_zero hbm hzero
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] at hnd
    exact ⟨b / 2, by omega⟩
  have ha4 := odd_coordinate_one_mod_four h.rotate hab.symm ha hao
  have hb4 := odd_coordinate_one_mod_four h.rotate.rotate hbm.symm hb hbo
  have cast_one (n : ℤ) (hn : n % 4 = 1) : (n : ZMod 4) = 1 := by
    have hd : (4 : ℤ) ∣ n - 1 := ⟨n / 4, by omega⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 1) 4).2 hd
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hn4 : ¬ (4 : ℤ) ∣ m := by
    intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd m 4).2 hd
    have hc := cast_markoff (p := 4) h
    rw [cast_one a ha4, cast_one b hb4, hz] at hc
    have absurd : ¬ Markoff (1 : ZMod 4) 1 0 := by unfold Markoff; decide
    exact absurd hc
  rw [Int.dvd_iff_emod_eq_zero] at he hn4
  exact ⟨ha4, hb4, by omega⟩

#print axioms label_matching_full_power
#print axioms positive_even_maximum

end MarkoffABC
