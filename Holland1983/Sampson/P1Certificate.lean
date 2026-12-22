module

public import Holland1983.Sampson.Data
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A certificate for the fit of the `p₁` distribution to Sampson's data

The numbers behind the bounds of `Holland1983/Sampson/P1.lean`, in exact integer arithmetic. For
each of the two models, with `ρ` free and with `ρ = 0`, there are

* a member of the `p₁` family with rational parameters close to the maximum likelihood estimates:
  the odds `exp (α_i)` (`outOdds`, in units of `10⁻⁵`), `exp (β_j)` (`inOdds`, in units of `10⁻¹²`)
  and the odds ratio `exp ρ` (in units of `10⁻⁴`), with a positive number in place of the odds 0 of
  the first column;
* a table of probabilities of the ties (`tieTable`, in units of `10⁻⁵`) whose row and column sums
  are exactly the margins of the data.

The weights of the four values of a dyad are integers in units of `10⁻³⁸`. -/

@[expose] public section

namespace Holland1983.Sampson.P1

open Finset

section Weights

variable (a b : Fin 18 → ℕ) (R : ℕ) (T U : Fin 18 → Fin 18 → ℕ) (i j : Fin 18)

/-- The weight `exp (α_i + β_j)` of a tie from `i` to `j` alone. -/
def tieWeight : ℕ := 10 ^ 21 * (a i * b j)

/-- The weight `exp (ρ + α_i + β_j + α_j + β_i)` of a mutual dyad. -/
def mutualWeight : ℕ := R * (a i * b j) * (a j * b i)

/-- The sum of the weights of the four values of a dyad. -/
def totalWeight : ℕ :=
  10 ^ 38 + tieWeight a b i j + tieWeight a b j i + mutualWeight a b R i j

/-- The weight of the value `(k, l)` of a dyad. -/
def valueWeight : Bool → Bool → ℕ
  | true, true => mutualWeight a b R i j
  | true, false => tieWeight a b i j
  | false, true => tieWeight a b j i
  | false, false => 10 ^ 38

/-- An upper bound, in units of `10⁻¹²`, of `q ^ 2 / p` for the probability `q = y / 10⁵` in the
table and the probability `p = w / Z` in the model. -/
def cellBound (Z y w : ℕ) : ℕ := Z * y ^ 2 * 10 ^ 12 / (w * 10 ^ 10) + 1

/-- The sum of `cellBound` over the four values of a dyad, for the probabilities `T i j`, `T j i` of
the ties and `U i j` of a mutual dyad: 1 and the chi-square distance of the table from the model. -/
def dyadBound : ℕ :=
  cellBound (totalWeight a b R i j) (10 ^ 5 + U i j - T i j - T j i) (10 ^ 38) +
    cellBound (totalWeight a b R i j) (T i j - U i j) (tieWeight a b i j) +
    cellBound (totalWeight a b R i j) (T j i - U i j) (tieWeight a b j i) +
    cellBound (totalWeight a b R i j) (U i j) (mutualWeight a b R i j)

/-- The probability of a mutual dyad in the model, in units of `10⁻⁵`. -/
def mutualTable : ℕ := 10 ^ 5 * mutualWeight a b R i j / totalWeight a b R i j

/-- The change of the probability of a mutual dyad when `ρ` changes by `10⁻³` and the probabilities
of the ties do not change, in units of `10⁻⁵`: `10⁻³` times the inverse of the sum of the inverses
of the four probabilities. -/
def mutualShift : ℕ :=
  100 * (10 ^ 38 * tieWeight a b i j * tieWeight a b j i * mutualWeight a b R i j) /
    (totalWeight a b R i j * (tieWeight a b i j * tieWeight a b j i * mutualWeight a b R i j +
      10 ^ 38 * tieWeight a b j i * mutualWeight a b R i j +
      10 ^ 38 * tieWeight a b i j * mutualWeight a b R i j +
      10 ^ 38 * tieWeight a b i j * tieWeight a b j i))

/-- `T` and `U` are a table of probabilities of dyads: the four probabilities of each dyad are
nonnegative, and the expected margins are the margins of Sampson's data. -/
def IsTable : Prop :=
  (∀ i j, i < j → U i j ≤ T i j ∧ U i j ≤ T j i ∧ T i j + T j i ≤ 10 ^ 5 + U i j) ∧
    (∀ i, T i i = 0) ∧ (∀ i, ∑ j, T i j = 10 ^ 5 * ∑ j, (sampson.1 i j).toNat) ∧
    ∀ j, ∑ i, T i j = 10 ^ 5 * ∑ i, (sampson.1 i j).toNat

instance : Decidable (IsTable T U) := by
  unfold IsTable
  infer_instance

end Weights

section FreeRho

/-- The odds of the rows for the maximum of the likelihood. -/
def outOdds : Fin 18 → ℕ :=
  ![94291, 14115, 21918, 37119, 21918, 37119, 37119, 14115, 21918, 14115, 37119, 37119, 17362,
    48671, 37119, 47917, 37119, 28320]

/-- The odds of the columns for the maximum of the likelihood. -/
def inOdds (j : Fin 18) : ℕ :=
  if j = 0 then 1 else 10 ^ 7 *
    ![0, 96533, 44969, 14857, 44969, 14857, 14857, 96533, 44969, 96533, 14857, 14857, 67643,
      5945, 14857, 21417, 14857, 27611] j

/-- The probabilities of the ties for the maximum of the likelihood. -/
def tieTable : Fin 18 → Fin 18 → ℕ :=
  ![![0, 47650, 29776, 12288, 29776, 12288, 12287, 47650, 29776, 47650, 12287, 12288, 38943, 5308,
      12288, 16801, 12288, 20656],
    ![0, 0, 23770, 12657, 23770, 12657, 12657, 33437, 23770, 33437, 12657, 12657, 28701, 6410,
      12657, 19643, 12657, 18463],
    ![0, 33089, 0, 12044, 22881, 12043, 12043, 33089, 22881, 33089, 12043, 12043, 27996, 6144,
      12043, 18923, 12043, 17606],
    ![0, 34349, 22170, 0, 22171, 10693, 10692, 34349, 22170, 34349, 10692, 10692, 28189, 5250,
      10692, 16518, 10692, 16332],
    ![0, 33089, 22881, 12043, 0, 12043, 12043, 33089, 22881, 33089, 12043, 12043, 27997, 6144,
      12043, 18923, 12043, 17606],
    ![0, 34349, 22170, 10692, 22171, 0, 10692, 34349, 22170, 34349, 10693, 10692, 28189, 5250,
      10692, 16518, 10692, 16332],
    ![0, 34349, 22170, 10692, 22171, 10692, 0, 34349, 22170, 34349, 10692, 10692, 28189, 5250,
      10692, 16519, 10692, 16332],
    ![0, 33437, 23770, 12657, 23770, 12657, 12657, 0, 23770, 33437, 12657, 12657, 28701, 6410,
      12657, 19643, 12657, 18463],
    ![0, 33089, 22881, 12043, 22881, 12043, 12043, 33089, 0, 33089, 12043, 12043, 27997, 6144,
      12043, 18923, 12043, 17606],
    ![0, 33437, 23770, 12657, 23770, 12657, 12657, 33437, 23770, 0, 12657, 12657, 28701, 6410,
      12657, 19643, 12657, 18463],
    ![0, 34349, 22171, 10692, 22170, 10692, 10692, 34349, 22170, 34349, 0, 10692, 28189, 5251,
      10692, 16518, 10692, 16332],
    ![0, 34349, 22170, 10692, 22171, 10692, 10692, 34349, 22171, 34349, 10692, 0, 28189, 5250,
      10692, 16518, 10692, 16332],
    ![0, 33105, 23309, 12418, 23309, 12418, 12418, 33105, 23309, 33105, 12418, 12418, 0, 6332,
      12418, 19427, 12418, 18073],
    ![0, 35792, 21994, 9689, 21994, 9689, 9690, 35792, 21994, 35792, 9690, 9690, 28805, 0, 9690,
      14452, 9690, 15557],
    ![0, 34349, 22171, 10692, 22170, 10692, 10692, 34349, 22171, 34349, 10692, 10692, 28189, 5250,
      0, 16518, 10692, 16332],
    ![0, 43396, 30165, 15871, 30164, 15871, 15871, 43396, 30165, 43396, 15871, 15871, 36887, 8151,
      15871, 0, 15871, 23183],
    ![0, 34349, 22171, 10692, 22170, 10692, 10692, 34349, 22171, 34349, 10692, 10692, 28189, 5250,
      10692, 16518, 0, 16332],
    ![0, 33473, 22491, 11481, 22491, 11481, 11482, 33473, 22491, 33473, 11481, 11481, 27949, 5796,
      11481, 17995, 11481, 0]]

/-- The probabilities of the mutual dyads for a slightly larger `ρ`. -/
def mutualTableHigh (i j : Fin 18) : ℕ :=
  mutualTable outOdds inOdds 234042 i j + mutualShift outOdds inOdds 234042 i j

/-- The probabilities of the mutual dyads for a slightly smaller `ρ`. -/
def mutualTableLow (i j : Fin 18) : ℕ :=
  mutualTable outOdds inOdds 234042 i j - mutualShift outOdds inOdds 234042 i j

theorem odds_pos : (∀ i, 0 < outOdds i) ∧ ∀ j, 0 < inOdds j := by
  decide +kernel

theorem isTable_high : IsTable tieTable mutualTableHigh := by
  decide +kernel

theorem isTable_low : IsTable tieTable mutualTableLow := by
  decide +kernel

/-- The expected numbers of mutual dyads, 15.00084 and 14.99744. -/
theorem sum_mutualTable :
    ∑ i, ∑ j with i < j, mutualTableHigh i j = 1500084 ∧
      ∑ i, ∑ j with i < j, mutualTableLow i j = 1499744 := by
  decide +kernel

/-- The chi-square distances from the model are less than `0.7 · 10⁻⁶` and `3.1 · 10⁻⁶`. -/
theorem sum_dyadBound :
    ∑ i, ∑ j with i < j, dyadBound outOdds inOdds 234042 tieTable mutualTableHigh i j ≤
        153 * 10 ^ 12 + 700000 ∧
      ∑ i, ∑ j with i < j, dyadBound outOdds inOdds 234042 tieTable mutualTableLow i j ≤
        153 * 10 ^ 12 + 3100000 := by
  decide +kernel

end FreeRho

section ZeroRho

/-- The odds of the rows for the maximum of the likelihood under `ρ = 0`. -/
def outOddsZero : Fin 18 → ℕ :=
  ![61646, 48631, 46184, 43945, 46184, 43945, 43945, 48631, 46184, 48631, 43945, 43945, 47386,
    42920, 43945, 66852, 43945, 45035]

/-- The odds of the columns for the maximum of the likelihood under `ρ = 0`. -/
def inOddsZero (j : Fin 18) : ℕ :=
  if j = 0 then 1 else 10 ^ 7 *
    ![0, 115542, 64860, 27973, 64860, 27973, 27973, 115542, 64860, 115542, 27973, 27973, 88046,
      13082, 27973, 46233, 27973, 45062] j

/-- The probabilities of the ties for the maximum of the likelihood under `ρ = 0`. -/
def tieTableZero : Fin 18 → Fin 18 → ℕ :=
  ![![0, 41598, 28563, 14708, 28563, 14708, 14708, 41598, 28563, 41598, 14707, 14708, 35181, 7463,
      14708, 22179, 14708, 21739],
    ![0, 0, 23979, 11974, 23979, 11974, 11974, 35975, 23979, 35975, 11974, 11974, 29981, 5982,
      11974, 18357, 11974, 17975],
    ![0, 34795, 0, 11441, 23050, 11441, 11441, 34795, 23050, 34795, 11441, 11441, 28908, 5698,
      11441, 17595, 11441, 17227],
    ![0, 33676, 22181, 0, 22181, 10947, 10947, 33676, 22180, 33676, 10947, 10947, 27897, 5436,
      10947, 16886, 10947, 16529],
    ![0, 34795, 23050, 11441, 0, 11441, 11441, 34795, 23050, 34795, 11441, 11441, 28908, 5698,
      11441, 17596, 11441, 17226],
    ![0, 33676, 22180, 10947, 22180, 0, 10947, 33676, 22181, 33676, 10947, 10947, 27898, 5436,
      10947, 16886, 10947, 16529],
    ![0, 33676, 22180, 10947, 22181, 10947, 0, 33676, 22181, 33676, 10947, 10947, 27897, 5436,
      10947, 16886, 10947, 16529],
    ![0, 35975, 23979, 11974, 23979, 11974, 11974, 0, 23979, 35975, 11975, 11974, 29980, 5982,
      11974, 18357, 11974, 17975],
    ![0, 34795, 23050, 11441, 23050, 11441, 11441, 34795, 0, 34795, 11441, 11441, 28908, 5698,
      11441, 17595, 11441, 17227],
    ![0, 35975, 23979, 11974, 23979, 11974, 11974, 35975, 23979, 0, 11974, 11974, 29981, 5982,
      11974, 18357, 11974, 17975],
    ![0, 33676, 22180, 10947, 22180, 10947, 10947, 33676, 22181, 33676, 0, 10947, 27898, 5436,
      10947, 16886, 10947, 16529],
    ![0, 33676, 22180, 10947, 22180, 10947, 10947, 33676, 22180, 33676, 10947, 0, 27898, 5437,
      10947, 16886, 10947, 16529],
    ![0, 35380, 23509, 11704, 23509, 11704, 11704, 35380, 23509, 35380, 11704, 11704, 0, 5838,
      11704, 17971, 11704, 17596],
    ![0, 33150, 21776, 10719, 21776, 10719, 10719, 33150, 21776, 33150, 10719, 10719, 27425, 0,
      10719, 16558, 10719, 16206],
    ![0, 33676, 22180, 10947, 22181, 10947, 10947, 33676, 22180, 33676, 10947, 10947, 27898, 5436,
      0, 16886, 10947, 16529],
    ![0, 43580, 30246, 15754, 30245, 15754, 15754, 43580, 30246, 43580, 15754, 15754, 37052, 8042,
      15754, 0, 15754, 23151],
    ![0, 33676, 22181, 10947, 22181, 10947, 10947, 33676, 22180, 33676, 10947, 10947, 27897, 5436,
      10947, 16886, 0, 16529],
    ![0, 34225, 22607, 11188, 22606, 11188, 11188, 34225, 22606, 34225, 11188, 11188, 28393, 5564,
      11188, 17233, 11188, 0]]

/-- The probabilities of the mutual dyads for independent ties. -/
def mutualTableZero (i j : Fin 18) : ℕ := tieTableZero i j * tieTableZero j i / 10 ^ 5

theorem oddsZero_pos : (∀ i, 0 < outOddsZero i) ∧ ∀ j, 0 < inOddsZero j := by
  decide +kernel

theorem isTable_zero : IsTable tieTableZero mutualTableZero := by
  decide +kernel

/-- The chi-square distance from the model with `ρ = 0` is less than `0.3 · 10⁻⁶`. -/
theorem sum_dyadBound_zero :
    ∑ i, ∑ j with i < j, dyadBound outOddsZero inOddsZero 10000 tieTableZero mutualTableZero i j ≤
      153 * 10 ^ 12 + 300000 := by
  decide +kernel

end ZeroRho

/-- The product over the dyads of the weights of their values in Sampson's data. -/
def dataWeight (a b : Fin 18 → ℕ) (R : ℕ) : ℕ :=
  ∏ i, ∏ j with i < j, valueWeight a b R i j (sampson.1 i j) (sampson.1 j i)

/-- The product over the dyads of the sums of the weights. -/
def normalizer (a b : Fin 18 → ℕ) (R : ℕ) : ℕ := ∏ i, ∏ j with i < j, totalWeight a b R i j

/-- The ratio of the likelihoods of the two models is between `4.01 · 10⁶` and `4.022 · 10⁶`. -/
theorem likelihood_ratio_bounds :
    4010000 * (normalizer outOdds inOdds 234042 * dataWeight outOddsZero inOddsZero 10000) ≤
        dataWeight outOdds inOdds 234042 * normalizer outOddsZero inOddsZero 10000 ∧
      dataWeight outOdds inOdds 234042 * normalizer outOddsZero inOddsZero 10000 ≤
        4022000 * (normalizer outOdds inOdds 234042 *
          dataWeight outOddsZero inOddsZero 10000) := by
  decide +kernel

end Holland1983.Sampson.P1
