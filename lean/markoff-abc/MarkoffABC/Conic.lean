import MarkoffABC.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

namespace MarkoffABC

open Real

noncomputable def largerRoot (m : ℝ) : ℝ := (3 * m + √(9 * m ^ 2 - 4)) / 2

theorem largerRoot_bounds {m : ℝ} (hm : 1 < m) :
    2 * m < largerRoot m ∧ largerRoot m < 3 * m := by
  have hs : 0 ≤ 9 * m ^ 2 - 4 := by nlinarith
  have heq := sq_sqrt hs
  have hn := sqrt_nonneg (9 * m ^ 2 - 4)
  have h₁ : m < √(9 * m ^ 2 - 4) := by
    by_contra! hh
    have hsquare : (√(9 * m ^ 2 - 4)) ^ 2 ≤ m ^ 2 := by gcongr
    nlinarith
  have h₂ : √(9 * m ^ 2 - 4) < 3 * m := by
    by_contra! hh
    have hsquare : (3 * m) ^ 2 ≤ (√(9 * m ^ 2 - 4)) ^ 2 := by gcongr
    nlinarith
  unfold largerRoot
  exact ⟨by linarith, by linarith⟩

theorem largerRoot_reciprocal {m : ℝ} (hm : 1 < m) :
    largerRoot m + (largerRoot m)⁻¹ = 3 * m ∧
      largerRoot m - (largerRoot m)⁻¹ = √(9 * m ^ 2 - 4) := by
  have hs := sq_sqrt (show 0 ≤ 9 * m ^ 2 - 4 by nlinarith)
  have hpos : 0 < largerRoot m := by linarith [(largerRoot_bounds hm).1]
  have hinv : (largerRoot m)⁻¹ = (3 * m - √(9 * m ^ 2 - 4)) / 2 := by
    apply inv_eq_of_mul_eq_one_left
    unfold largerRoot
    nlinarith only [hs]
  rw [hinv]
  unfold largerRoot
  constructor <;> ring

theorem conjugate_product {a b m lam : ℝ} (h : Markoff a b m) (hl : lam ≠ 0)
    (ht : lam + lam⁻¹ = 3 * m) :
    (a * lam - b) * (a * lam⁻¹ - b) = -m ^ 2 := by
  have hh := mul_inv_cancel₀ hl
  unfold Markoff at h
  linear_combination h - a * b * ht + a ^ 2 * hh

theorem conjugate_positive {a b m lam : ℝ} (h : Markoff a b m) (hm : 0 < m)
    (ha : 0 < a) (hl : 1 < lam) (ht : lam + lam⁻¹ = 3 * m) :
    0 < a * lam - b := by
  have hl₀ : 0 < lam := by linarith
  have hdiff : lam⁻¹ < lam := by linarith [inv_lt_one_of_one_lt₀ hl]
  have hgt : a * lam⁻¹ - b < a * lam - b := by
    linarith [mul_lt_mul_of_pos_left hdiff ha]
  have hprod := conjugate_product h hl₀.ne' ht
  have hh : (a * lam - b) * (a * lam⁻¹ - b) < 0 := by
    rw [hprod]
    exact neg_neg_of_pos (sq_pos_of_pos hm)
  rcases mul_neg_iff.mp hh with hsign | hsign
  · exact hsign.1
  · linarith [hsign.1, hsign.2]

noncomputable def coordinate (m lam a b : ℝ) : ℝ := log ((a * lam - b) / m)

theorem coordinate_factors {a b m lam : ℝ} (h : Markoff a b m) (hm : 0 < m)
    (ha : 0 < a) (hl : 1 < lam) (ht : lam + lam⁻¹ = 3 * m) :
    a * lam - b = m * exp (coordinate m lam a b) ∧
      a * lam⁻¹ - b = -m * exp (-coordinate m lam a b) := by
  have hpos := conjugate_positive h hm ha hl ht
  have hl₀ : 0 < lam := by linarith
  have hprod := conjugate_product h hl₀.ne' ht
  rw [coordinate, exp_neg, exp_log (div_pos hpos hm)]
  constructor
  · field_simp
  · rw [show -m * ((a * lam - b) / m)⁻¹ = -m ^ 2 / (a * lam - b) by
      field_simp [hm.ne', hpos.ne']]
    exact (eq_div_iff hpos.ne').2 (by simpa [mul_comm] using hprod)

theorem coordinate_injective {a b a' b' m lam : ℝ}
    (h : Markoff a b m) (h' : Markoff a' b' m) (hm : 0 < m)
    (ha : 0 < a) (ha' : 0 < a') (hl : 1 < lam)
    (ht : lam + lam⁻¹ = 3 * m)
    (he : coordinate m lam a b = coordinate m lam a' b') : a = a' ∧ b = b' := by
  obtain ⟨hp, hn⟩ := coordinate_factors h hm ha hl ht
  obtain ⟨hp', hn'⟩ := coordinate_factors h' hm ha' hl ht
  rw [he] at hp hn
  have hd : lam⁻¹ < lam := by linarith [inv_lt_one_of_one_lt₀ hl]
  have heq : (a - a') * (lam - lam⁻¹) = 0 := by
    linear_combination hp - hp' - hn + hn'
  have haa : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hd.ne'))
  exact ⟨haa, by rw [haa] at hp; linarith⟩

theorem coordinate_translate {a b m lam : ℝ} (h : Markoff a b m) (hm : 0 < m)
    (ha : 0 < a) (hl : 1 < lam) (ht : lam + lam⁻¹ = 3 * m) :
    coordinate m lam b (3 * m * b - a) = coordinate m lam a b - log lam := by
  have hl₀ : 0 < lam := by linarith
  have hpos := conjugate_positive h hm ha hl ht
  have heq : b * lam - (3 * m * b - a) = (a * lam - b) / lam := by
    rw [div_eq_mul_inv]
    linear_combination b * ht - a * mul_inv_cancel₀ hl₀.ne'
  unfold coordinate
  rw [heq, div_right_comm, log_div (div_pos hpos hm).ne' hl₀.ne']

theorem coordinate_reflect {a b m lam : ℝ} (h : Markoff a b m) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hl : 1 < lam) (ht : lam + lam⁻¹ = 3 * m) :
    coordinate m lam b a = log lam - coordinate m lam a b := by
  have hl₀ : 0 < lam := by linarith
  have h1 := conjugate_positive h hm ha hl ht
  have h2 := conjugate_positive h.swap hm hb hl ht
  have hs : lam ^ 2 + 1 = 3 * m * lam := by
    linear_combination lam * ht - mul_inv_cancel₀ hl₀.ne'
  have hprod : (a * lam - b) * (b * lam - a) = lam * m ^ 2 := by
    unfold Markoff at h
    linear_combination -lam * h + a * b * hs
  have hquot : (a * lam - b) / m * ((b * lam - a) / m) = lam := by
    field_simp
    nlinarith only [hprod]
  have hlog := congrArg log hquot
  rw [log_mul (div_pos h1 hm).ne' (div_pos h2 hm).ne'] at hlog
  unfold coordinate
  linarith

theorem sorted_coordinate {a b m lam : ℝ} (h : Markoff a b m) (hm : 1 < m)
    (ha : 1 ≤ a) (hab : a < b) (hbm : b ≤ m)
    (hl : 2 * m < lam) (ht : lam + lam⁻¹ = 3 * m) :
    0 < coordinate m lam a b ∧ coordinate m lam a b < log lam / 2 := by
  have hm₀ : 0 < m := by linarith
  have hl₀ : 1 < lam := by linarith
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hd : m < a * lam - b := by nlinarith [mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ lam by linarith)]
  have hp : 0 < (a * lam - b) / m := div_pos (by linarith) hm₀
  constructor
  · exact log_pos ((lt_div_iff₀ hm₀).mpr (by linarith))
  · have hdiff : a * lam - b < b * lam - a := by
      nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < lam + 1 by linarith)]
    have hlog : coordinate m lam a b < coordinate m lam b a :=
      log_lt_log hp (div_lt_div_of_pos_right hdiff hm₀)
    rw [coordinate_reflect h hm₀ ha₀ hb₀ hl₀ ht] at hlog
    linarith

theorem determinant_formula {a b a' b' m lam : ℝ}
    (h : Markoff a b m) (h' : Markoff a' b' m) (hm : 0 < m)
    (ha : 0 < a) (ha' : 0 < a') (hl : 1 < lam) (ht : lam + lam⁻¹ = 3 * m) :
    let d := coordinate m lam a' b' - coordinate m lam a b
    det (a, b) (a', b') = m ^ 2 / (lam - lam⁻¹) * (exp d - exp (-d)) := by
  obtain ⟨hp, hn⟩ := coordinate_factors h hm ha hl ht
  obtain ⟨hp', hn'⟩ := coordinate_factors h' hm ha' hl ht
  have hd : 0 < lam - lam⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hl]
  dsimp
  rw [show -(coordinate m lam a' b' - coordinate m lam a b) =
      coordinate m lam a b - coordinate m lam a' b' by ring,
    show exp (coordinate m lam a' b' - coordinate m lam a b) =
      exp (coordinate m lam a' b') * exp (-coordinate m lam a b) by
        rw [sub_eq_add_neg, exp_add],
    show exp (coordinate m lam a b - coordinate m lam a' b') =
      exp (coordinate m lam a b) * exp (-coordinate m lam a' b') by
        rw [sub_eq_add_neg, exp_add]]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd.ne').2
  unfold det
  dsimp
  calc
    _ = (a * lam - b) * (a' * lam⁻¹ - b') -
          (a' * lam - b') * (a * lam⁻¹ - b) := by ring
    _ = _ := by rw [hp, hn', hp', hn]; ring

theorem determinant_bound {m lam d : ℝ} (hm : 0 < m) (hl : m < lam - lam⁻¹)
    (hd : 0 < d) :
    0 < m ^ 2 / (lam - lam⁻¹) * (exp d - exp (-d)) ∧
      m ^ 2 / (lam - lam⁻¹) * (exp d - exp (-d)) < m * exp d := by
  have hl' : 0 < lam - lam⁻¹ := lt_trans hm hl
  have hexp := exp_lt_exp.mpr (show -d < d by linarith)
  have hcoef : m ^ 2 / (lam - lam⁻¹) < m :=
    (div_lt_iff₀ hl').2 (by nlinarith [mul_pos hm (sub_pos.mpr hl)])
  have hcoef' : 0 < m ^ 2 / (lam - lam⁻¹) := by positivity
  constructor
  · exact mul_pos hcoef' (sub_pos.mpr hexp)
  · calc
      _ ≤ m ^ 2 / (lam - lam⁻¹) * exp d := by
        exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-d)]) hcoef'.le
      _ < _ := mul_lt_mul_of_pos_right hcoef (exp_pos _)

noncomputable def distanceDet (m L d : ℝ) : ℝ := m ^ 2 * sinh d / sinh L

theorem concave_log_sinh : ConcaveOn ℝ (Set.Ioi 0) (fun x => log (sinh x)) := by
  have hderiv {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun x => log (sinh x)) (cosh x / sinh x) x := by
    simpa [div_eq_mul_inv, mul_comm] using
      (hasDerivAt_sinh x).log (sinh_pos_iff.mpr hx).ne'
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi (0 : ℝ))
  · exact fun x hx => (hderiv hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => (hderiv hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(hderiv hx).deriv, (hderiv hy).deriv]
    apply (div_le_div_iff₀ (sinh_pos_iff.mpr hy) (sinh_pos_iff.mpr hx)).2
    have hh := sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
    rw [sinh_sub] at hh
    linarith only [hh]

theorem distanceDet_product {m L x y z : ℝ} (hm : 0 < m)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hspan : x + y + z ≤ L) :
    distanceDet m L x * distanceDet m L y * distanceDet m L z ≤
      distanceDet m L (L / 3) ^ 3 := by
  have hL : 0 < L := by linarith
  have hxy : 0 < (x + y) / 2 := by positivity
  have hconc := concave_log_sinh.2
  have h₁ := hconc (x := x) (y := y) hx hy
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hconc (x := (x + y) / 2) (y := z) hxy hz
      (a := 2 / 3) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at h₁
  rw [show 2 / 3 * ((x + y) / 2) + 1 / 3 * z = (x + y + z) / 3 by ring] at h₂
  have h₃ : log (sinh ((x + y + z) / 3)) ≤ log (sinh (L / 3)) :=
    log_le_log (sinh_pos_iff.mpr (by positivity))
      (sinh_le_sinh.mpr (by linarith))
  have hsx := sinh_pos_iff.mpr hx
  have hsy := sinh_pos_iff.mpr hy
  have hsz := sinh_pos_iff.mpr hz
  have hsL := sinh_pos_iff.mpr (show 0 < L / 3 by positivity)
  have hprod : sinh x * sinh y * sinh z ≤ sinh (L / 3) ^ 3 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hsz.ne', log_mul hsx.ne' hsy.ne', log_pow]
    norm_num
    linarith only [h₁, h₂, h₃]
  have hh := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ (m ^ 2 / sinh L) ^ 3 by positivity)
  simp only [distanceDet]
  have hmul (t : ℝ) : m ^ 2 * t / sinh L = m ^ 2 / sinh L * t := by ring
  simp only [hmul]
  linear_combination hh

theorem three_point_numerical_bound {m L Q : ℝ} (hm : 0 < m) (hL : 0 < L)
    (htrace : 2 * cosh L = 3 * m)
    (hproduct : m ^ 2 * Q ^ 4 ≤ distanceDet m L (L / 3) ^ 3) :
    3 * Q ^ 2 < m := by
  let v := 2 * cosh (2 * (L / 3))
  have hv : 2 ≤ v := by
    dsimp [v]
    linarith [one_le_cosh (2 * (L / 3))]
  have hs := sinh_three_mul (L / 3)
  rw [show 3 * (L / 3) = L by ring] at hs
  have hc := cosh_two_mul (L / 3)
  have hunit := cosh_sq_sub_sinh_sq (L / 3)
  have hden : sinh L = sinh (L / 3) * (1 + v) := by
    dsimp [v]
    linear_combination hs - 2 * sinh (L / 3) * hc - 2 * sinh (L / 3) * hunit
  have hpos : 0 < sinh (L / 3) := sinh_pos_iff.mpr (by linarith)
  have hf : distanceDet m L (L / 3) = m ^ 2 / (1 + v) := by
    unfold distanceDet
    rw [hden]
    have hz : 1 + v ≠ 0 := by linarith
    field_simp
  have htriple := cosh_three_mul (2 * (L / 3))
  rw [show 3 * (2 * (L / 3)) = 2 * L by ring, cosh_two_mul] at htriple
  have hv3 : v ^ 3 - 3 * v = (3 * m) ^ 2 - 2 := by
    dsimp [v]
    linear_combination -2 * htriple - 2 * cosh_sq_sub_sinh_sq L +
      (2 * cosh L + 3 * m) * htrace
  have hcube : (3 * m) ^ 2 < (1 + v) ^ 3 := by
    nlinarith only [hv3, hv, sq_nonneg v]
  have hden₀ : 0 < 1 + v := by linarith
  rw [hf, div_pow] at hproduct
  have hclear := (le_div_iff₀ (pow_pos hden₀ _)).mp hproduct
  by_contra! hcontra
  have hQ : 0 < Q ^ 2 := by nlinarith
  have hM : m ^ 2 ≤ 9 * Q ^ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcontra) (show 0 ≤ 3 * Q ^ 2 + m by positivity)]
  have hQ4 : 0 < Q ^ 4 := by simpa only [← pow_mul] using pow_pos hQ 2
  have hlow := mul_lt_mul_of_pos_left hcube (mul_pos (pow_pos hm 2) hQ4)
  have hfinal := mul_le_mul_of_nonneg_left hM (show 0 ≤ m ^ 4 by positivity)
  nlinarith only [hclear, hlow, hfinal]

#print axioms determinant_formula
#print axioms distanceDet_product
#print axioms three_point_numerical_bound

end MarkoffABC
