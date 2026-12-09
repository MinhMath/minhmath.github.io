import MarkoffABC.Sampling

namespace MarkoffABC

private abbrev Mask := Bool × Bool × Bool × Bool

def maskBit (mask : Mask) : Fin 4 → Bool :=
  ![mask.1, mask.2.1, mask.2.2.1, mask.2.2.2]

private noncomputable def min4 (f : Fin 4 → ℝ) : ℝ := min (min (f 0) (f 1)) (min (f 2) (f 3))
private noncomputable def max4 (f : Fin 4 → ℝ) : ℝ := max (max (f 0) (f 1)) (max (f 2) (f 3))
private noncomputable def spread4 (f : Fin 4 → ℝ) : ℝ := max4 f - min4 f

private theorem sorted_spread (f : Fin 4 → ℝ) (hf : Function.Injective f) :
    f (sorting f hf 3) - f (sorting f hf 0) = spread4 f := by
  let e := sorting f hf
  have h := sorted_sorting f hf
  have hmin (i : Fin 4) : f (e 0) ≤ f i := by
    have hh := h.monotone (show (0:Fin 4) ≤ e.symm i by exact Fin.zero_le _)
    simpa [e] using hh
  have hmax (i : Fin 4) : f i ≤ f (e 3) := by
    have hh := h.monotone (show e.symm i ≤ (3:Fin 4) by
      have := (e.symm i).isLt
      change (e.symm i).val ≤ 3
      omega)
    simpa [e] using hh
  have h0 : f (e 0) = min4 f := by
    apply le_antisymm
    · exact le_min (le_min (hmin 0) (hmin 1)) (le_min (hmin 2) (hmin 3))
    · generalize e 0 = i
      fin_cases i <;> unfold min4 <;> first
      | exact (min_le_left _ _).trans (min_le_left _ _)
      | exact (min_le_left _ _).trans (min_le_right _ _)
      | exact (min_le_right _ _).trans (min_le_left _ _)
      | exact (min_le_right _ _).trans (min_le_right _ _)
  have h3 : f (e 3) = max4 f := by
    apply le_antisymm
    · generalize e 3 = i
      fin_cases i <;> unfold max4 <;> first
      | exact (le_max_left _ _).trans (le_max_left _ _)
      | exact (le_max_right _ _).trans (le_max_left _ _)
      | exact (le_max_left _ _).trans (le_max_right _ _)
      | exact (le_max_right _ _).trans (le_max_right _ _)
    · exact max_le (max_le (hmax 0) (hmax 1)) (max_le (hmax 2) (hmax 3))
  change f (e 3) - f (e 0) = _
  rw [h3, h0]
  rfl

private theorem spread_shift (f : Fin 4 → ℝ) (C : ℝ) :
    spread4 (fun i => C + f i) = spread4 f := by
  unfold spread4 max4 min4
  simp only [← add_max, ← add_min]
  ring

private theorem spread_neg (f : Fin 4 → ℝ) :
    spread4 (fun i => -f i) = spread4 f := by
  unfold spread4 max4 min4
  have hmax (a b : ℝ) : max (-a) (-b) = -min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  have hmin (a b : ℝ) : min (-a) (-b) = -max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
  simp only [hmax, hmin]
  ring

private theorem spread_affine (f : Fin 4 → ℝ) (C dir : ℝ) (hdir : dir = 1 ∨ dir = -1) :
    spread4 (fun i => C + dir * f i) = spread4 f := by
  rw [spread_shift]
  rcases hdir with rfl | rfl
  · simp
  · simpa only [neg_one_mul] using spread_neg f

private def endpointRaw {m : ℕ} (p q : Fin 4 → Point m) (mask : Mask) (i : Fin 4) : Point m :=
  if maskBit mask i then p i else q i

private theorem mask_position_injective (d : Fin 4 → ℝ) (hd : StrictMono d)
    (hpos : ∀ i, 0 < d i) (mask : Mask) :
    Function.Injective (fun i => signed (maskBit mask i) (d i)) := by
  intro i j h
  have hi := hpos i
  have hj := hpos j
  change signed (maskBit mask i) (d i) = signed (maskBit mask j) (d j) at h
  unfold signed at h
  split_ifs at h <;> first | linarith | exact hd.injective (by linarith)

theorem endpoint_abc {m : ℕ} {K ε : ℝ}
    (hm : 1 < m) (he : 0 ≤ ε) (habc : ABCWithConstant (1+ε) K)
    (base : Point m) (p q : Fin 4 → Point m)
    (dist : Fin 4 → ℝ) (C dir : ℝ) (hdir : dir = 1 ∨ dir = -1)
    (hd : StrictMono dist) (hpos : ∀ i, 0 < dist i)
    (hp : ∀ i, (p i).x = C + dir * dist i)
    (hq : ∀ i, (q i).x = C - dir * dist i)
    (hflip : ∀ prime ∈ m.primeFactors, prime ≠ 2 → ∀ i,
        Point.sign prime base (q i) = !Point.sign prime base (p i)) :
    (1/8 - 3*ε) * Real.log m - (4*(1+ε)-2) *
      (7/4*dist 0 + 7/4*(dist 1-dist 0) + 3/2*(dist 2-dist 1) + (dist 3-dist 2)) ≤
       Real.log K := by
  let raw := endpointRaw p q
  have hcoord (mask : Mask) (i : Fin 4) :
      (raw mask i).x = C + dir * signed (maskBit mask i) (dist i) := by
    unfold raw endpointRaw signed
    split_ifs
    · rw [hp]
    · rw [hq]; ring
  have hdir' : dir ≠ 0 := by rcases hdir with h | h <;> simp [h]
  have hinj (mask : Mask) : Function.Injective (fun i => (raw mask i).x) := by
    intro i j hij
    have h := congrArg (fun t : ℝ => t-C) hij
    change (raw mask i).x - C = (raw mask j).x - C at h
    rw [hcoord, hcoord] at h
    apply mask_position_injective dist hd hpos mask
    exact mul_left_cancel₀ hdir' (by linarith only [h])
  let sorted := fun mask : Mask => raw mask ∘ sorting (fun i => (raw mask i).x) (hinj mask)
  have hord (mask : Mask) : StrictMono (fun i => (sorted mask i).x) :=
    sorted_sorting (fun i => (raw mask i).x) (hinj mask)
  have hrow (mask : Mask) (prime : ℕ) :
      pointRow base (sorted mask) prime = pointRow base (raw mask) prime :=
    row_permute (fun i => Point.sign prime base (raw mask i)) _
  have hspan (mask : Mask) : span (sorted mask) =
      signedSpan mask (dist 0) (dist 1) (dist 2) (dist 3) := by
    have hh := sorted_spread (fun i => (raw mask i).x) (hinj mask)
    change span (sorted mask) = _ at hh
    rw [hh, show (fun i => (raw mask i).x) = _ from funext (hcoord mask),
      spread_affine _ _ _ hdir]
    rfl
  have hLow : 2 * Real.log m ≤ integral masks (fun _ => 1) (fun a => primeScore 1 base (sorted a)) := by
    apply integral_prime_lower
    intro prime hprime
    by_cases htwo : prime = 2
    · subst prime
      have hr (mask : Mask) : pointRow base (sorted mask) 2 = 0 := by
        norm_num [pointRow, Point.sign, Nat.prime_two, row, twoLabels]
      simp only [hr, primeCoefficient, ↓reduceIte]
      rw [integral_const]
      norm_num [masks]
    · let f := fun i => Point.sign prime base (p i)
      have hb (mask : Mask) : (fun i => Point.sign prime base (raw mask i)) =
          flip mask (!f 0) (!f 1) (!f 2) (!f 3) := by
        funext i
        have hf := hflip prime hprime htwo i
        unfold raw endpointRaw
        fin_cases i <;> simp only [maskBit, flip] <;>
          split <;> simp_all [f]
      have hcoeff (mask : Mask) : primeCoefficient 1 (pointRow base (sorted mask) prime) =
          (scoreAtOne (flip mask (!f 0) (!f 1) (!f 2) (!f 3)) : ℝ) := by
        rw [hrow, pointRow, hb, scoreAtOne_cast]
      rw [integral_congr _ _ (fun a _ => hcoeff a)]
      unfold integral
      simp only [one_mul]
      have hh := endpoint_odd_prime_score (!f 0) (!f 1) (!f 2) (!f 3)
      have hcast := congrArg (fun x : Int => (x : ℝ)) hh
      simp only [Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_ofNat] at hcast
      exact hcast.ge
  have hUpper := integral_perturbed_abc hm he habc base masks (fun _ => 1) sorted
    (fun _ _ => by norm_num) (fun a _ => hord a)
  have hMass : (masks.map fun _ => (1:ℝ)).sum = 16 := by norm_num [masks]
  rw [hMass, integral_congr _ _ (fun a _ => hspan a)] at hUpper
  have hS := endpoint_span (hpos 0) (hd (by decide : (0:Fin 4)<1))
    (hd (by decide : (1:Fin 4)<2)) (hd (by decide : (2:Fin 4)<3))
  have hS' : integral masks (fun _ => 1)
      (fun a => signedSpan a (dist 0) (dist 1) (dist 2) (dist 3)) =
      16 * (7/4*dist 0 + 7/4*(dist 1-dist 0) + 3/2*(dist 2-dist 1) + (dist 3-dist 2)) := by
    unfold integral
    simp only [one_mul]
    linarith only [hS]
  rw [hS'] at hUpper
  nlinarith only [hLow, hUpper]

end MarkoffABC
