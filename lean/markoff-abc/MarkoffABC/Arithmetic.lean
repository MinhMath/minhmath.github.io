import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Squarefree.Basic

namespace MarkoffABC

def Markoff {R : Type*} [CommRing R] (a b m : R) : Prop :=
  a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m

theorem Markoff.swap {R : Type*} [CommRing R] {a b m : R}
    (h : Markoff a b m) : Markoff b a m := by
  unfold Markoff at *
  linear_combination h

theorem Markoff.rotate {R : Type*} [CommRing R] {a b m : R}
    (h : Markoff a b m) : Markoff b m a := by
  unfold Markoff at *
  linear_combination h

theorem Markoff.vieta {R : Type*} [CommRing R] {a b m : R}
    (h : Markoff a b m) : Markoff a b (3 * a * b - m) := by
  unfold Markoff at *
  linear_combination h

theorem Markoff.vieta_mul {R : Type*} [CommRing R] {a b m : R}
    (h : Markoff a b m) : m * (3 * a * b - m) = a ^ 2 + b ^ 2 := by
  unfold Markoff at h
  linear_combination -h

theorem descent {a b c : ℤ} (h : Markoff a b c)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hbase : a ≠ 1 ∨ b ≠ 1) :
    0 < 3 * a * b - c ∧ 3 * a * b - c < b ∧ b < c := by
  let c' := 3 * a * b - c
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hmul : c * c' = a ^ 2 + b ^ 2 := h.vieta_mul
  have hc' : 0 < c' := by
    by_contra! hnonpos
    have hnonpos' := mul_nonpos_of_nonneg_of_nonpos hc.le hnonpos
    nlinarith [sq_pos_of_pos ha, sq_nonneg b]
  have hneg : a ^ 2 - (3 * a - 2) * b ^ 2 < 0 := by
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with h1 | h1
    · have hb1 : 1 < b := by omega
      have ha1 : a = 1 := h1.symm
      rw [ha1]
      nlinarith [mul_pos (show 0 < b - 1 by omega) (show 0 < b + 1 by omega)]
    · have habsq : a ^ 2 ≤ b ^ 2 := by gcongr
      have hprod := mul_pos (show 0 < 3 * a - 3 by omega) (sq_pos_of_pos hb)
      nlinarith only [habsq, hprod]
  have hfactor : (b - c) * (b - c') = a ^ 2 - (3 * a - 2) * b ^ 2 := by
    dsimp [c']
    unfold Markoff at h
    linear_combination -h
  have hproduct : (b - c) * (b - c') < 0 := hfactor ▸ hneg
  rcases mul_neg_iff.mp hproduct with hsign | hsign
  · omega
  · omega

private theorem coprime_vieta {a b c : ℤ}
    (h : IsCoprime a (3 * a * b - c)) : IsCoprime a c := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u + 3 * b * v, -v, ?_⟩
  linear_combination huv

theorem sorted_coprime {a b c : ℤ} (h : Markoff a b c) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) : IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c := by
  generalize hn : c.toNat = n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    by_cases hbase : a = 1 ∧ b = 1
    · rw [hbase.1, hbase.2]
      exact ⟨⟨1, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨1, 0, by simp⟩⟩
    · let c' := 3 * a * b - c
      have hd : 0 < c' ∧ c' < b ∧ b < c :=
        descent h ha hab hbc (by push_neg at hbase; omega)
      have hv : Markoff a b c' := h.vieta
      have hnew : IsCoprime a b ∧ IsCoprime a c' ∧ IsCoprime b c' := by
        rcases le_total c' a with hca | hac
        · obtain ⟨hca', hcb', hab'⟩ :=
            ih b.toNat (by omega) hv.rotate.rotate hd.1 hca hab rfl
          exact ⟨hab', hca'.symm, hcb'.symm⟩
        · obtain ⟨hac', hab', hcb'⟩ :=
            ih b.toNat (by omega) hv.swap.rotate ha hac hd.2.1.le rfl
          exact ⟨hab', hac', hcb'.symm⟩
      exact ⟨hnew.1, coprime_vieta hnew.2.1,
        coprime_vieta (a := b) (b := a) (by simpa [c', mul_comm, mul_left_comm] using hnew.2.2)⟩

theorem sorted_product {a b m : ℤ} (h : Markoff a b m)
    (ha : 0 < a) (hab : a ≤ b) (hbm : b ≤ m) :
    a * b ≤ m ∧ a ^ 2 ≤ m := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm : 0 < m := lt_of_lt_of_le hb hbm
  have ham := hab.trans hbm
  have hasq : a ^ 2 ≤ m ^ 2 := by gcongr
  have hbsq : b ^ 2 ≤ m ^ 2 := by gcongr
  have hmul : a * b ≤ m := by
    by_contra! hlt
    unfold Markoff at h
    nlinarith only [h, hasq, hbsq, mul_pos (sub_pos.mpr hlt) hm]
  exact ⟨hmul, (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)])⟩

theorem sorted_second_unique {a b b' m : ℤ} (h : Markoff a b m) (h' : Markoff a b' m)
    (ha : 0 < a) (hm : 0 < m) (hb : b ≤ m) (hb' : b' ≤ m) : b = b' := by
  have hprod : (b - b') * (b + b' - 3 * a * m) = 0 := by
    unfold Markoff at h h'
    linear_combination h - h'
  have hnot : b + b' - 3 * a * m ≠ 0 := by
    have hm' := mul_nonneg (show 0 ≤ a - 1 by omega) hm.le
    intro hzero
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hnot)

def det {R : Type*} [CommRing R] (x y : R × R) : R :=
  x.2 * y.1 - x.1 * y.2

theorem plucker {R : Type*} [CommRing R] (w x y z : R × R) :
    det w x * det y z + det w z * det x y = det w y * det x z := by
  unfold det
  ring

theorem matching_prime_power {p a b a' b' m : ℤ} {e : Nat}
    (hp : Prime p) (h : Markoff a b m) (h' : Markoff a' b' m)
    (hpm : p ^ e ∣ m) (hn : ¬p ∣ a' * b + a * b' - 3 * m * a * a') :
    (p ^ e) ^ 2 ∣ (a' * b - a * b') := by
  have identity :
      (a' * b - a * b') * (a' * b + a * b' - 3 * m * a * a') =
        m ^ 2 * (a ^ 2 - a' ^ 2) := by
    unfold Markoff at h h'
    linear_combination a' ^ 2 * h - a ^ 2 * h'
  have hd : (p ^ e) ^ 2 ∣ (a' * b - a * b') * (a' * b + a * b' - 3 * m * a * a') := by
    rw [identity]
    exact (pow_dvd_pow_of_dvd hpm 2).trans (dvd_mul_right _ _)
  rw [← pow_mul] at hd ⊢
  exact hp.pow_dvd_of_dvd_mul_right _ hn hd

theorem exponent_loss (e : ℕ) (he : 0 < e) : 3 * e ≤ 4 * e - 1 := by omega

end MarkoffABC
