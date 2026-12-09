import MarkoffABC.Conic
import MarkoffABC.Residues
import MarkoffABC.Statements
import Mathlib.Data.Finset.Sort

namespace MarkoffABC

structure Point (m : ℕ) where
  a : ℤ
  b : ℤ
  equation : Markoff a b (m : ℤ)
  a_pos : 0 < a
  b_pos : 0 < b

namespace Point

variable {m : ℕ}

theorem m_pos (P : Point m) : 0 < m := by
  by_contra! hn
  have hz : m = 0 := by omega
  have h := P.equation
  simp [hz, Markoff] at h
  nlinarith [sq_pos_of_pos P.a_pos, sq_nonneg P.b]

theorem coprime (P : Point m) : IsCoprime P.a P.b ∧
    IsCoprime P.a (m : ℤ) ∧ IsCoprime P.b (m : ℤ) :=
  P.equation.coprime P.a_pos P.b_pos (by exact_mod_cast P.m_pos)

def ofRepresentation (ab : ℕ × ℕ) (h : ab ∈ representations m) : Point m where
  a := ab.1
  b := ab.2
  equation := (mem_representations.mp h).2.2.2
  a_pos := by have := (mem_representations.mp h).1; omega
  b_pos := by have := mem_representations.mp h; omega

theorem strict_ab (ab : ℕ × ℕ) (hm : 2 < m) (h : ab ∈ representations m) :
    ab.1 < ab.2 := by
  obtain ⟨ha, hab, hbm, hM⟩ := mem_representations.mp h
  by_contra! hba
  have heq : ab.1 = ab.2 := by omega
  have hc := (ofRepresentation ab h).coprime.1
  change IsCoprime (ab.1 : ℤ) (ab.2 : ℤ) at hc
  rw [← heq, isCoprime_self, Int.isUnit_iff] at hc
  have ha1 : ab.1 = 1 := by omega
  have hh := hM
  rw [← heq, ha1] at hh
  unfold Markoff at hh
  norm_num at hh
  have hm' : (2 : ℤ) < m := by omega
  nlinarith only [hh, mul_pos (show 0 < (m : ℤ) - 1 by omega) (sub_pos.mpr hm')]

def reflect (P : Point m) : Point m :=
  ⟨P.b, P.a, P.equation.swap, P.b_pos, P.a_pos⟩

def translate (P : Point m) : Point m where
  a := P.b
  b := 3 * (m : ℤ) * P.b - P.a
  equation := by simpa [mul_comm, mul_left_comm] using P.equation.rotate.vieta.swap.rotate
  a_pos := P.b_pos
  b_pos := by
    have h := P.equation.rotate.vieta_mul
    change P.a * (3 * P.b * (m : ℤ) - P.a) = _ at h
    by_contra! hn
    nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos P.a_pos.le hn,
      sq_pos_of_pos P.b_pos, sq_nonneg (m : ℤ)]

def translateBack (P : Point m) : Point m := P.reflect.translate.reflect

theorem equation_real (P : Point m) : Markoff (P.a : ℝ) (P.b : ℝ) (m : ℝ) := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) P.equation
  simpa only [Markoff, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h

noncomputable def period (m : ℕ) : ℝ := Real.log (largerRoot m)

noncomputable def x (P : Point m) : ℝ := coordinate m (largerRoot m) P.a P.b

theorem x_reflect (P : Point m) (hm : 1 < m) : P.reflect.x = period m - P.x := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hg : 1 < largerRoot (m : ℝ) := by linarith [(largerRoot_bounds hm').1]
  exact coordinate_reflect P.equation_real (by positivity)
    (by exact_mod_cast P.a_pos) (by exact_mod_cast P.b_pos) hg (largerRoot_reciprocal hm').1

theorem x_translate (P : Point m) (hm : 1 < m) : P.translate.x = P.x - period m := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hg : 1 < largerRoot (m : ℝ) := by linarith [(largerRoot_bounds hm').1]
  simpa only [x, translate, period, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
    coordinate_translate P.equation_real (by positivity) (by exact_mod_cast P.a_pos) hg
      (largerRoot_reciprocal hm').1

theorem x_translateBack (P : Point m) (hm : 1 < m) :
    P.translateBack.x = P.x + period m := by
  rw [translateBack, x_reflect _ hm, x_translate _ hm, x_reflect _ hm]
  ring

theorem x_representation (ab : ℕ × ℕ) (hm : 2 < m) (h : ab ∈ representations m) :
    0 < (ofRepresentation ab h).x ∧ (ofRepresentation ab h).x < period m / 2 := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hh := mem_representations.mp h
  have hp : Markoff (ab.1 : ℝ) (ab.2 : ℝ) (m : ℝ) := by
    simpa [ofRepresentation] using (ofRepresentation ab h).equation_real
  simpa only [x, period, ofRepresentation, Int.cast_natCast] using
    sorted_coordinate hp hm' (by exact_mod_cast hh.1)
      (by exact_mod_cast strict_ab ab hm h) (by exact_mod_cast hh.2.2.1)
      (largerRoot_bounds hm').1 (largerRoot_reciprocal hm').1

theorem x_inj (P Q : Point m) (hm : 1 < m) (heq : P.x = Q.x) : P = Q := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hRoot : 1 < largerRoot (m : ℝ) := by linarith [(largerRoot_bounds hm').1]
  have he := coordinate_injective P.equation_real Q.equation_real (by positivity)
    (by exact_mod_cast P.a_pos) (by exact_mod_cast Q.a_pos) hRoot (largerRoot_reciprocal hm').1 heq
  have h₁ : P.a = Q.a := by exact_mod_cast he.1
  have h₂ : P.b = Q.b := by exact_mod_cast he.2
  cases P
  cases Q
  simp_all

def determinant (P Q : Point m) : ℕ := (det (P.a, P.b) (Q.a, Q.b)).toNat

theorem determinant_pos_and_bound (P Q : Point m) (hm : 1 < m) (h : P.x < Q.x) :
    0 < P.determinant Q ∧
      Real.log (P.determinant Q) < Real.log (m : ℝ) + (Q.x - P.x) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := by positivity
  have hRoot : 1 < largerRoot (m : ℝ) := by linarith [(largerRoot_bounds hm').1]
  have hdiff : (m : ℝ) < largerRoot (m : ℝ) - (largerRoot (m : ℝ))⁻¹ := by
    rw [(largerRoot_reciprocal hm').2]
    by_contra! hh
    have hsq : (√(9 * (m : ℝ) ^ 2 - 4)) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    nlinarith [Real.sq_sqrt (show 0 ≤ 9 * (m : ℝ) ^ 2 - 4 by nlinarith)]
  have heq := determinant_formula P.equation_real Q.equation_real hm₀
    (by exact_mod_cast P.a_pos) (by exact_mod_cast Q.a_pos) hRoot (largerRoot_reciprocal hm').1
  change det ((P.a : ℝ), (P.b : ℝ)) ((Q.a : ℝ), (Q.b : ℝ)) = _ at heq
  have hh := determinant_bound hm₀ hdiff (sub_pos.mpr h)
  have hDet : 0 < det ((P.a : ℝ), (P.b : ℝ)) ((Q.a : ℝ), (Q.b : ℝ)) ∧
      det ((P.a : ℝ), (P.b : ℝ)) ((Q.a : ℝ), (Q.b : ℝ)) < m * Real.exp (Q.x - P.x) := by
    rw [heq]
    exact hh
  have hDetInt : 0 < det (P.a, P.b) (Q.a, Q.b) := by
    have hpos := hDet.1
    dsimp [det] at hpos ⊢
    exact_mod_cast hpos
  have hncast : (P.determinant Q : ℝ) = det ((P.a : ℝ), (P.b : ℝ)) ((Q.a : ℝ), (Q.b : ℝ)) := by
    have hh := Int.toNat_of_nonneg hDetInt.le
    simp only [determinant]
    rw [← Int.cast_natCast, hh]
    simp [det]
  have hn : 0 < P.determinant Q := by unfold determinant; omega
  refine ⟨hn, ?_⟩
  have hlog := Real.log_lt_log hDet.1 hDet.2
  rw [Real.log_mul hm₀.ne' (Real.exp_pos _).ne', Real.log_exp, ← hncast] at hlog
  exact hlog

/-- Extract any requested number of sorted representatives on the open
half-period, as long as there are that many representations. -/
theorem exists_ordered_representations {count : ℕ} (hm : 2 < m)
    (hcount : count ≤ multiplicity m) :
    ∃ q : Fin count → Point m, StrictMono (fun i => (q i).x) ∧
      ∀ i, 0 < (q i).x ∧ (q i).x < period m / 2 := by
  classical
  let f := fun ab : (representations m) => (ofRepresentation ab.1 ab.2).x
  have hInjective : Function.Injective f := by
    intro a b hab
    have he := x_inj (ofRepresentation a.1 a.2) (ofRepresentation b.1 b.2) (by omega) hab
    apply Subtype.ext
    apply Prod.ext
    · have h := congrArg Point.a he
      change ((a.1.1 : ℕ) : ℤ) = ((b.1.1 : ℕ) : ℤ) at h
      exact_mod_cast h
    · have h := congrArg Point.b he
      change ((a.1.2 : ℕ) : ℤ) = ((b.1.2 : ℕ) : ℤ) at h
      exact_mod_cast h
  let coords := (representations m).attach.image f
  have hc : coords.card = multiplicity m := by
    unfold coords multiplicity
    rw [Finset.card_image_of_injective _ hInjective, Finset.card_attach]
  let ranked := fun i : Fin count => coords.orderEmbOfFin hc (Fin.castLE hcount i)
  have hRanked : StrictMono ranked := fun _ _ h => (coords.orderEmbOfFin hc).strictMono h
  have hWitness (i : Fin count) : ∃ ab : (representations m), f ab = ranked i := by
    obtain ⟨ab, _, hab⟩ := Finset.mem_image.mp (coords.orderEmbOfFin_mem hc (Fin.castLE hcount i))
    exact ⟨ab, hab⟩
  choose pairs hpairs using hWitness
  let q := fun i => ofRepresentation (pairs i).1 (pairs i).2
  refine ⟨q, ?_, fun i => x_representation _ hm (pairs i).2⟩
  have hx (i : Fin count) : (q i).x = ranked i := hpairs i
  intro i j hij
  change (q i).x < (q j).x
  rw [hx i, hx j]
  exact hRanked hij

end Point

end MarkoffABC
