import MarkoffABC.Rows

namespace MarkoffABC

def masks : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => (a, b, c, d)

def flip (mask : Bool × Bool × Bool × Bool) (a b c d : Bool) : Fin 4 → Bool :=
  ![mask.1 ^^ a, mask.2.1 ^^ b, mask.2.2.1 ^^ c, mask.2.2.2 ^^ d]

def scoreAtOne (labels : Fin 4 → Bool) : Int :=
  if row labels = 0 then 4 else if row labels = 2 then -1 else 0

/-- The sixteen independent sign choices have total prime score 2, hence mean 1/8. -/
theorem endpoint_odd_prime_score :
    ∀ a b c d : Bool, (masks.map fun mask => scoreAtOne (flip mask a b c d)).sum = 2 := by
  decide

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def signedSpan (mask : Bool × Bool × Bool × Bool) (a b c d : ℝ) : ℝ :=
  let p := signed mask.1 a
  let q := signed mask.2.1 b
  let r := signed mask.2.2.1 c
  let s := signed mask.2.2.2 d
  max (max p q) (max r s) - min (min p q) (min r s)

private theorem absOrderCases {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    max a b = b ∧ max a (-b) = a ∧ max (-a) b = b ∧ max (-a) (-b) = -a ∧
      min a b = a ∧ min a (-b) = -b ∧ min (-a) b = -a ∧ min (-a) (-b) = -b := by
  exact ⟨max_eq_right hab.le, max_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_left (by linarith), min_eq_left hab.le, min_eq_right (by linarith),
    min_eq_left (by linarith), min_eq_right (by linarith)⟩

/-- At either endpoint, use distances measured from that endpoint in
increasing order. This gives its four coefficients in the span average. -/
theorem endpoint_span {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ((masks.map fun mask => signedSpan mask a b c d).sum) / 16 =
      7 / 4 * a + 7 / 4 * (b - a) + 3 / 2 * (c - b) + (d - c) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  obtain ⟨ab₁, ab₂, ab₃, ab₄, ab₅, ab₆, ab₇, ab₈⟩ := absOrderCases ha hab
  obtain ⟨ac₁, ac₂, ac₃, ac₄, ac₅, ac₆, ac₇, ac₈⟩ := absOrderCases ha (hab.trans hbc)
  obtain ⟨ad₁, ad₂, ad₃, ad₄, ad₅, ad₆, ad₇, ad₈⟩ := absOrderCases ha (hab.trans (hbc.trans hcd))
  obtain ⟨bc₁, bc₂, bc₃, bc₄, bc₅, bc₆, bc₇, bc₈⟩ := absOrderCases hb hbc
  obtain ⟨bd₁, bd₂, bd₃, bd₄, bd₅, bd₆, bd₇, bd₈⟩ := absOrderCases hb (hbc.trans hcd)
  obtain ⟨cd₁, cd₂, cd₃, cd₄, cd₅, cd₆, cd₇, cd₈⟩ := absOrderCases hc hcd
  simp [masks, signedSpan, signed, ab₁, ab₂, ab₃, ab₄, ab₅, ab₆, ab₇, ab₈,
    ac₁, ac₂, ac₃, ac₄, ac₅, ac₆, ac₇, ac₈, ad₁, ad₃, ad₆, ad₈,
    bc₁, bc₂, bc₇, bc₈, bd₁, bd₈,
    cd₁, cd₂, cd₃, cd₄, cd₅, cd₆, cd₇, cd₈]
  ring

#print axioms endpoint_odd_prime_score
#print axioms endpoint_span

end MarkoffABC
