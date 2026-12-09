import Lean

/-! Exact arithmetic for the appendix of "A uniform bound for Markoff multiplicity
under the abc conjecture". All coefficients are natural numbers up to the
signed score. The mixture totals use one common positive denominator. -/

namespace MarkoffABC.Appendix

structure Coefficients where
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  deriving Repr, DecidableEq

def Coefficients.one : Coefficients := ⟨0, 0, 0, 0⟩

def Coefficients.insert (p : Coefficients) (w : Nat) : Coefficients :=
  ⟨p.e1 + w, p.e2 + w * p.e1, p.e3 + w * p.e2, p.e4 + w * p.e3⟩

def Coefficients.mul (p q : Coefficients) : Coefficients :=
  ⟨p.e1 + q.e1,
   p.e2 + p.e1 * q.e1 + q.e2,
   p.e3 + p.e2 * q.e1 + p.e1 * q.e2 + q.e3,
   p.e4 + p.e3 * q.e1 + p.e2 * q.e2 + p.e1 * q.e3 + q.e4⟩

def coefficients (weights : List Nat) : Coefficients :=
  weights.foldl Coefficients.insert Coefficients.one

def score (positive negative : Coefficients) : Int :=
  4 * (positive.e4 + negative.e4 : Nat) - (positive.e2 * negative.e2 : Nat)

/-- Each pair is a weight and its number of occurrences. -/
def groups (listNumber : Nat) : List (Nat × Nat) :=
  match listNumber with
  | 1 => [(5, 29), (4, 10), (3, 8), (2, 6), (1, 8)]
  | 2 => [(4, 33), (3, 14), (2, 10), (1, 10)]
  | 3 => [(5, 32), (4, 12), (3, 10), (2, 8), (1, 10)]
  | 4 => [(5, 29), (4, 12), (3, 12), (2, 12), (1, 10)]
  | _ => []

def weights (listNumber : Nat) : List Nat :=
  let runs :=
    match listNumber with
    | 3 => [(1, 5), (2, 4), (3, 5), (4, 6), (5, 32), (4, 6), (3, 5), (2, 4), (1, 5)]
    | 4 => [(1, 5), (2, 6), (3, 6), (4, 6), (5, 29), (4, 6), (3, 6), (2, 6), (1, 5)]
    | n => groups n
  runs.flatMap fun (w, count) => List.replicate count w

/-- All possible splits of a block of equal weights between the two labels. -/
def groupSplits (w count : Nat) : List (Coefficients × Coefficients) :=
  (List.range (count + 1)).map fun a =>
    (coefficients (List.replicate a w), coefficients (List.replicate (count - a) w))

def minimumScoreFrom (splits : List (List (Coefficients × Coefficients)))
    (positive negative : Coefficients) (best : Int) : Int :=
  match splits with
  | [] => min best (score positive negative)
  | group :: rest =>
    group.foldl (fun bound (a, b) =>
      minimumScoreFrom rest (positive.mul a) (negative.mul b) bound) best

def total (listNumber : Nat) : Nat := (coefficients (weights listNumber)).e4

def minimumScore (listNumber : Nat) : Int :=
  minimumScoreFrom ((groups listNumber).map fun (w, n) => groupSplits w n)
    Coefficients.one Coefficients.one (4 * total listNumber)

def reportedMinimum (listNumber : Nat) : Nat :=
  match listNumber with
  | 1 => 5447177
  | 2 => 3961012
  | 3 => 11716172
  | 4 => 11906610
  | _ => 0

theorem totals :
    (total 1, total 2, total 3, total 4) =
      (102082963, 65072682, 183414381, 181184268) := by decide

theorem minimum_one : minimumScore 1 = 5447177 := by native_decide
theorem minimum_two : minimumScore 2 = 3961012 := by native_decide
theorem minimum_three : minimumScore 3 = 11716172 := by native_decide
theorem minimum_four : minimumScore 4 = 11906610 := by native_decide

structure Choice where
  listNumber : Nat
  skipped : Nat
  weight : Nat
  deriving Repr

def choices : List Choice := [
  ⟨0, 0, 1142857⟩,
  ⟨1, 1, 1671755⟩,
  ⟨2, 1, 577178⟩,
  ⟨3, 24, 317305⟩,
  ⟨3, 26, 439409⟩,
  ⟨3, 27, 129460⟩,
  ⟨3, 36, 250203⟩,
  ⟨3, 38, 324668⟩,
  ⟨3, 43, 125841⟩,
  ⟨3, 57, 123332⟩,
  ⟨3, 65, 307718⟩,
  ⟨3, 66, 109314⟩,
  ⟨3, 68, 287915⟩,
  ⟨3, 71, 292199⟩,
  ⟨3, 72, 188520⟩,
  ⟨3, 74, 266588⟩,
  ⟨3, 75, 179716⟩,
  ⟨3, 78, 50893⟩,
  ⟨3, 82, 251016⟩,
  ⟨3, 100, 161893⟩,
  ⟨3, 104, 72951⟩,
  ⟨3, 106, 193859⟩,
  ⟨3, 107, 293821⟩,
  ⟨3, 109, 198760⟩,
  ⟨3, 110, 113172⟩,
  ⟨3, 112, 187390⟩,
  ⟨3, 113, 194922⟩,
  ⟨3, 114, 72353⟩,
  ⟨3, 116, 270141⟩,
  ⟨3, 119, 235993⟩,
  ⟨3, 120, 45749⟩,
  ⟨3, 122, 271469⟩,
  ⟨3, 144, 154551⟩,
  ⟨3, 145, 89517⟩,
  ⟨3, 146, 124375⟩,
  ⟨3, 148, 318602⟩,
  ⟨3, 150, 215085⟩,
  ⟨3, 152, 266720⟩,
  ⟨3, 155, 195810⟩,
  ⟨3, 157, 196338⟩,
  ⟨3, 160, 263534⟩,
  ⟨3, 162, 179258⟩,
  ⟨3, 163, 87886⟩,
  ⟨3, 184, 248906⟩,
  ⟨3, 187, 281558⟩,
  ⟨3, 190, 413426⟩,
  ⟨3, 193, 272928⟩,
  ⟨3, 194, 48085⟩,
  ⟨3, 196, 104570⟩,
  ⟨3, 197, 335839⟩,
  ⟨3, 200, 317172⟩,
  ⟨3, 203, 268174⟩,
  ⟨4, 27, 208816⟩,
  ⟨4, 28, 487996⟩,
  ⟨4, 72, 170371⟩,
  ⟨4, 73, 49922⟩,
  ⟨4, 151, 185535⟩
]

def points : Nat := 500

/-- This denominator is divisible by 8 and by twice every list total. -/
def denominator : Nat := 8 * total 1 * total 2 * total 3 * total 4

def mixtureWeight : Nat := (choices.map Choice.weight).sum

/-- The numerator of the cut probability for each gap in a list. -/
def cutNumerators (listNumber : Nat) : Array Nat := Id.run do
  let list := weights listNumber
  let t := total listNumber
  return ((List.range (list.length + 1)).map fun i =>
    t - ((coefficients (list.take i)).e4 + (coefficients (list.drop i)).e4)).toArray

def scoreNumerator (choice : Choice) : Nat :=
  choice.weight *
    if choice.listNumber = 0 then denominator / 8
    else (denominator / total choice.listNumber) * reportedMinimum choice.listNumber

/-- The score numerator is the manuscript's WS multiplied by the denominator. -/
def weightedScoreNumerator : Nat := (choices.map scoreNumerator).sum

/-- Endpoint coefficients multiplied by four, indexed from the nearest endpoint. -/
def endpointCoefficients : Array Nat := #[7, 7, 6, 4]

def addMirrored (gaps : Array Nat) (gap amount : Nat) : Array Nat :=
  (gaps.modify gap (· + amount)).modify (points - gap) (· + amount)

def addChoice (gaps : Array Nat) (choice : Choice) : Array Nat := Id.run do
  let mut result := gaps
  if choice.listNumber = 0 then
    for i in [:endpointCoefficients.size] do
      result := addMirrored result i
        (denominator / 8 * choice.weight * endpointCoefficients[i]!)
  else
    let cut := cutNumerators choice.listNumber
    let multiplier := denominator / (2 * total choice.listNumber) * choice.weight
    for i in [:cut.size] do
      result := addMirrored result (choice.skipped + i) (multiplier * cut[i]!)
  return result

def gapNumerators : Array Nat :=
  choices.foldl addChoice (Array.replicate (points + 1) 0)

/-- The largest gap numerator is the manuscript's WM multiplied by the denominator. -/
def weightedMaxNumerator : Nat := gapNumerators.foldl max 0

theorem windowsFit : choices.all
    (fun c => c.listNumber ≤ 4 && c.skipped + (weights c.listNumber).length ≤ points) =
      true := by decide

theorem mixtureWeight_value : mixtureWeight = 14833334 := by decide

theorem weightedMax_value :
    8 * weightedMaxNumerator = 7999999 * denominator := by native_decide

theorem weightedGap_bounds :
    weightedMaxNumerator + 86 * denominator < weightedScoreNumerator ∧
    weightedScoreNumerator < weightedMaxNumerator + 87 * denominator := by native_decide

/-- The two inequalities in (margin), after clearing positive denominators
with epsilon = 1/100000000. -/

theorem margin_exact :
    100000000 * weightedScoreNumerator >
      503 * mixtureWeight * denominator + 100000002 * weightedMaxNumerator ∧
    100000002 * weightedMaxNumerator < 100000000 * mixtureWeight * denominator := by
  native_decide

#print axioms totals
#print axioms minimum_four
#print axioms weightedGap_bounds
#print axioms margin_exact

end MarkoffABC.Appendix
