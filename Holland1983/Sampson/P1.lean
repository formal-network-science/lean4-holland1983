module

public import Holland1983.External.HollandLeinhardt1981.DyadFamily
public import Holland1983.Sampson.Data
public import Mathlib.Probability.Distributions.Gamma
import Holland1981.Basic.Probability.ChiSquaredOne
import Holland1981.Sampson.Logarithms
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The fit of the `p₁` distribution to Sampson's data

Section 4 compares the stochastic blockmodel with reciprocity with the fit of the `p₁` distribution
of Holland and Leinhardt to the same data. The bounds for the likelihood are those of the
formalization of Holland and Leinhardt (1981), whose parameters `Holland1981.Certificate.freeParams`
and `Holland1981.Certificate.zeroParams` nearly attain its least upper bounds, without a condition
on `ρ` and for `ρ = 0`. -/

@[expose] public section

namespace Holland1983

open Finset MeasureTheory ProbabilityTheory

/-- The log-likelihood of the `p₁` distribution for Sampson's data, maximized over `θ`, the
productivities `α` and the attractivenesses `β` for a given `ρ`. It is a supremum because the first
column of the adjacency matrix is zero, so that the likelihood increases as `β₁` tends to `-∞`. -/
noncomputable def sampsonP1Profile (ρ : ℝ) : ℝ :=
  ⨆ t : ℝ × (Fin 18 → ℝ) × (Fin 18 → ℝ),
    Real.log (External.HollandLeinhardt1981.p1Prob ρ t.1 t.2.1 t.2.2 sampson.1)

section Bounds

open External.HollandLeinhardt1981 Holland1981.Boundary Holland1981.Certificate

/-- The probability function of the `p₁` distribution is that of Holland and Leinhardt (1981). -/
private lemma p1Prob_eq (ρ θ : ℝ) (α β : Fin 18 → ℝ) :
    p1Prob ρ θ α β sampson.1 = Holland1981.p1 ⟨ρ, θ, α, β⟩ Holland1981.sampson := by
  have h (x : Holland1981.AdjMatrix 18) :
      p1Weight ρ θ α β x.1 = Holland1981.weight ⟨ρ, θ, α, β⟩ x := rfl
  rw [p1Prob, sum_subtype (p := fun y : Fin 18 → Fin 18 → Bool ↦ ∀ i, y i i = false)
    (F := inferInstance) _ (by simp), show sampson.1 = Holland1981.sampson.1 by decide +kernel]
  simp only [h]
  exact div_eq_mul_inv _ _

/-- The likelihood of a `p₁` distribution is at most the value for `β₁ = -∞`. -/
private lemma log_p1Prob_le_log_lik (ρ θ : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob ρ θ α β sampson.1) ≤ Real.log (lik ⟨ρ, θ, α, β⟩) := by
  rw [p1Prob_eq]
  exact Real.log_le_log (Holland1981.p1_pos _ _)
    (p1_le_dyadProb_limitTables _ inDegree_sampson_zero)

/-- The log-likelihood is at most that of the member `π₀`, less a multiple of the change of `ρ`. -/
private lemma log_p1Prob_le {C : Set ℝ} {π₀ : Holland1981.Params 18} (h₀ : IsNearMax C π₀) {ρ : ℝ}
    (hρ : ρ ∈ C) (θ : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob ρ θ α β sampson.1) ≤
      Real.log (lik π₀) + 1e-18 - 4.9e-12 * |ρ - π₀.ρ| := by
  obtain ⟨π, h1, h2, h3, -, h4⟩ := exists_normalized ⟨ρ, θ, α, β⟩
  have h1 : π.ρ = ρ := h1
  obtain ⟨δ, h5, -, h6⟩ := h₀.exists_log_lik_sub_le (h1 ▸ hρ) h2 h3
  have h7 := log_p1Prob_le_log_lik ρ θ α β
  rw [lik, ← h4, ← lik] at h7
  rw [h1] at h5
  linarith

private lemma sampsonP1Profile_le {C : Set ℝ} {π₀ : Holland1981.Params 18} (h₀ : IsNearMax C π₀)
    {ρ : ℝ} (hρ : ρ ∈ C) :
    sampsonP1Profile ρ ≤ Real.log (lik π₀) + 1e-18 - 4.9e-12 * |ρ - π₀.ρ| :=
  ciSup_le fun _ ↦ log_p1Prob_le h₀ hρ _ _ _

/-- The likelihood for `β₁ = -∞` is the limit of the likelihoods as `β₁ → -∞`. -/
private lemma log_lik_le_sampsonP1Profile (π : Holland1981.Params 18) :
    Real.log (lik π) ≤ sampsonP1Profile π.ρ := by
  have h := ((tendsto_dyadProb (tendsto_tables 0 π) Holland1981.sampson).log (lik_pos π).ne')
  refine le_of_tendsto h (.of_forall fun s ↦ ?_)
  rw [← Holland1981.p1_eq_dyadProb, ← p1Prob_eq π.ρ π.θ π.α (Function.update π.β 0 s)]
  exact le_ciSup (f := fun t : ℝ × (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦
    Real.log (p1Prob π.ρ t.1 t.2.1 t.2.2 sampson.1))
    ⟨_, Set.forall_mem_range.2 fun _ ↦ log_p1Prob_le isNearMax_freeParams (Set.mem_univ _) _ _ _⟩
    (π.θ, π.α, Function.update π.β 0 s)

/-- **p. 131** (`holland1983:p1-fit`). The fit of the `p₁` distribution to Sampson's data: the
likelihood maximized over the other parameters has a maximum in `ρ`, and every maximum is at a `ρ̂`
within 0.002 of 3.153. The paper prints the estimate 3.14 of Holland and Leinhardt. -/
theorem sampson_p1_fit :
    (∃ ρ, ∀ ρ', sampsonP1Profile ρ' ≤ sampsonP1Profile ρ) ∧
      ∀ ρ, (∀ ρ', sampsonP1Profile ρ' ≤ sampsonP1Profile ρ) → |ρ - 3.153| ≤ 0.002 := by
  constructor
  · obtain ⟨π, -, -, -, hmax⟩ := isNearMax_freeParams.exists_isMax isClosed_univ
    exact ⟨π.ρ, fun ρ ↦ (ciSup_le fun _ ↦ (log_p1Prob_le_log_lik _ _ _ _).trans
      (Real.log_le_log (lik_pos _) (hmax _ (Set.mem_univ _)))).trans
        (log_lik_le_sampsonP1Profile π)⟩
  · intro ρ hρ
    have h1 := (log_lik_le_sampsonP1Profile freeParams).trans
      ((hρ _).trans (sampsonP1Profile_le isNearMax_freeParams (Set.mem_univ ρ)))
    have h2 : |ρ - freeParams.ρ| ≤ 1e-6 := by
      norm_num at h1 ⊢
      linarith
    have h3 : |freeParams.ρ - 3.15292| ≤ 2e-5 := abs_log_oddsRatio_sub_le
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith

/-- **p. 131** (`holland1983:p1-llr`). The likelihood ratio statistic for testing `ρ = 0` in the
`p₁` distribution is 30.41 for Sampson's data. -/
theorem sampson_p1_llr :
    |2 * ((⨆ ρ, sampsonP1Profile ρ) - sampsonP1Profile 0) - 30.41| ≤ 0.005 := by
  have hle (ρ : ℝ) : sampsonP1Profile ρ ≤ Real.log (lik freeParams) + 1e-18 := by
    linarith [sampsonP1Profile_le isNearMax_freeParams (Set.mem_univ ρ),
      abs_nonneg (ρ - freeParams.ρ)]
  have h1 := ciSup_le hle
  have h2 := (log_lik_le_sampsonP1Profile freeParams).trans
    (le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ freeParams.ρ)
  have h3 := sampsonP1Profile_le isNearMax_zeroParams (Set.mem_singleton 0)
  have h4 := log_lik_le_sampsonP1Profile zeroParams
  rw [rho_zeroParams] at h3 h4
  obtain ⟨h5, h6⟩ := log_lik_sub_log_lik
  rw [abs_le]
  norm_num at h1 h3 h5 h6 ⊢
  constructor <;> linarith

end Bounds

/-- **p. 131** (`holland1983:p1-llr-significant`). The value 30.41 is much larger than the
conventional significance levels of the chi-square distribution on one degree of freedom: larger
values have probability less than `10⁻⁶`. -/
theorem chiSquared_tail_p1_llr :
    (gammaMeasure (1 / 2) (1 / 2)).real (Set.Ici 30.41) < 1e-6 := by
  refine (gammaMeasure_half_Ici_le (by norm_num)).trans_lt ?_
  have h1 : 2.7 ^ 15 ≤ Real.exp (30.41 / 2) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by norm_num : ((15 : ℕ) : ℝ) * 1 ≤ 30.41 / 2))
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  norm_num at h1 ⊢
  linarith

end Holland1983
