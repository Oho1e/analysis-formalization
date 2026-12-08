import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperAmplitudePartials
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperCoordinateExpansion
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperDirectionalExtraction
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperScaledWindowJets
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperWindowRepresentation

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff NNReal

theorem paper_scaled_amplitude_budget_of_partials (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : PaperAmplitudePartialBudget amp N M) :
    PaperScaledAmplitudeBudget amp N (12 ^ N * (M : ℝ)) := by
  intro k order x y ξ
  have entry := paper_amplitude_opNorm_le_of_axis_bounds
    (iteratedFDeriv ℝ k (paperScaledAmplitude amp x y ξ) 0)
    (fun choices => paper_scaled_amplitude_coordinate_bound amp smooth N M budget k order x y ξ choices)
  rw [mul_assoc]
  exact entry.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) order) (by positivity))

def paperCutAmplitudeFactor (ψ : ContDiffBump (0 : E)) (k : ℕ) : ℝ≥0 :=
  ⟨paperWindowJetFactor (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff) k ^ 2 * 12 ^ k, by positivity⟩

theorem paper_cut_amplitude_scaled_budget (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : PaperAmplitudePartialBudget amp N M) :
    PaperScaledAmplitudeBudget (paperWindowAmplitude ψ amp) N (paperCutAmplitudeFactor ψ N * M : ℝ≥0) := by
  let window : SchwartzMap E ℝ := ψ.hasCompactSupport.toSchwartzMap ψ.contDiff
  have cropped := (paper_scaled_amplitude_budget_of_partials amp smooth N M budget).window window smooth
  change PaperScaledAmplitudeBudget _ N ((paperWindowJetFactor window N ^ 2 * 12 ^ N) * (M : ℝ))
  rw [mul_assoc]
  exact cropped

theorem paper_cut_amplitude_partial_budget (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : PaperAmplitudePartialBudget amp N M) :
    PaperAmplitudePartialBudget (paperWindowAmplitude ψ amp) N (paperCutAmplitudeFactor ψ N * M) :=
  paper_partial_budget_of_scaled_jets _ (paperWindowAmplitude_smooth ψ amp smooth) N _
    (paper_cut_amplitude_scaled_budget ψ amp smooth N M budget)

theorem paper_cut_amplitude_qualitative (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (estimates : PaperAmplitudePartialEstimates amp) :
    CompactRadianTwoPointOrderOne (paperWindowAmplitude ψ amp) ψ.rOut ψ.rOut ∧
      RadianOrdinaryDirectionalAmplitudeBounds (paperWindowAmplitude ψ amp) := by
  have cropped := paperWindowAmplitude_smooth ψ amp smooth
  have per (k : ℕ) : ∃ M : ℝ, PaperScaledAmplitudeBudget (paperWindowAmplitude ψ amp) k M := by
    obtain ⟨M, bound⟩ := estimates.finite k
    exact ⟨_, paper_cut_amplitude_scaled_budget ψ amp smooth k M bound⟩
  exact ⟨⟨cropped, paperWindowAmplitude_outputSupport ψ amp, paperWindowAmplitude_inputSupport ψ amp,
    orderOneInputDeriv_of_paperScaledAmplitudeBudget cropped per⟩,
    radian_ordinary_directional_amplitude_bounds_of_paper_scaled _ cropped per⟩

theorem paper_cut_amplitude_finite (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (hN : 16 ≤ N) (M : ℝ≥0) (budget : PaperAmplitudePartialBudget amp N M) :
    let cap := paperCutAmplitudeFactor ψ N * M
    RadianFiniteDirectionalAmplitudeBudget (paperWindowAmplitude ψ amp) N cap ∧
      ∀ H : ℝ, RadianAmplitudeLowFrequencyJetBudget H (paperWindowAmplitude ψ amp) (cap * (1 + max H 0)) := by
  intro cap
  have scaled := paper_cut_amplitude_scaled_budget ψ amp smooth N M budget
  exact ⟨radian_finite_directional_amplitude_budget_of_paper_scaled _
    (paperWindowAmplitude_smooth ψ amp smooth) N _ scaled, fun H => scaled.lowFrequency H hN⟩

end AnalysisFormalization.A03
