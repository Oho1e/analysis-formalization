import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperTailAtOne
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperTailCoordinates
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperWindowAmplitudeBridge
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperWindowOperatorGap

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff ENNReal NNReal Topology

structure PaperFreezingAmplitudeInput (amp : E → E → E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2)
  compactBase : ∃ S : Set (E × E), IsCompact S ∧ ∀ x y ξ, (x,y) ∉ S → amp x y ξ = 0
  estimates : PaperAmplitudePartialEstimates amp

structure PaperFreezingKernelInput (K : E → E → ℂ) : Prop where
  regular : ContDiff ℝ 1 (uncurry K)
  compact : HasCompactSupport (uncurry K)

structure PaperP2BudgetNumbers where
  amplitude : ℝ≥0
  low : ℝ≥0
  tail : ℝ≥0
  principal : ℝ≥0
  kernel : ℝ≥0
  lower : ℝ≥0

def paperP2NumbersFromPartials (ψ : ContDiffBump (0 : E)) (N : ℕ) (H : ℝ)
    (amp tail principal kernel lower : ℝ≥0) : PaperP2BudgetNumbers :=
  let full := paperCutAmplitudeFactor ψ N * amp
  let radius : ℝ≥0 := ⟨1 + max H 0, by have := le_max_right H (0 : ℝ); linarith⟩
  let far := paperWindowTailFactor ψ 8 * (4 ^ N * tail)
  ⟨full, full * 2, max far (radius ^ 8 * (full * radius + principal)),
    principal, paperWindowKernelC1Factor ψ * kernel, lower⟩

theorem paper_window_symbol_inputs (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ))
    (Rb : ℝ) (cut : SchwartzMap E ℂ) (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (N : ℕ) (hN : 16 ≤ N) (H : ℝ) (hH : 1 ≤ H) (Mamp Mtail Mreg MK Mlower : ℝ≥0)
    (a : E → E → ℝ)
    (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (amp : E → E → E → ℂ) (amplitude : PaperFreezingAmplitudeInput amp)
    (fullBudget : PaperAmplitudePartialBudget amp N Mamp)
    (tail : PaperTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
    (tailBudget : PaperFiniteTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) N Mtail)
    (regBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg) :
    let ψ := paperFreezingWindow outer hc Rb
    let numbers := paperP2NumbersFromPartials ψ N H Mamp Mtail Mreg MK Mlower
    let cropped := paperWindowAmplitude ψ amp
    let remainder := fun x ξ => cropped x x ξ - (a x ξ : ℂ)
    CompactRadianTwoPointOrderOne cropped ψ.rOut ψ.rOut ∧
      RadianOrdinaryDirectionalAmplitudeBounds cropped ∧
      RadianFiniteDirectionalAmplitudeBudget cropped N numbers.amplitude ∧
      RadianAmplitudeLowFrequencyJetBudget 1 cropped numbers.low ∧
      RadianOrderZeroSymbolTail 1 remainder ∧
      RadianFiniteSymbolBudgetOn {ξ | 1 < ‖ξ‖} remainder numbers.tail ∧
      RawPrincipalLowFrequencyJetBudget Rb cut 1 a numbers.principal := by
  intro ψ numbers cropped remainder
  obtain ⟨compact, directions⟩ := paper_cut_amplitude_qualitative ψ amp amplitude.smooth amplitude.estimates
  obtain ⟨directional, low⟩ := paper_cut_amplitude_finite ψ amp amplitude.smooth N hN Mamp fullBudget
  have cover : closedBall (0 : E) Rb ⊆ ball 0 ψ.rIn :=
    subset_union_right.trans (paperFreezingWindow_bounds outer hc Rb).1
  have high := paper_window_tail_of_estimates ψ Rb H hH cover amp amplitude.smooth a haSmooth haSupport
    tail.toPaperTailEstimates
  have highFinite := paper_window_tail_finite_budget ψ Rb H hH cover amp amplitude.smooth a haSmooth
    haSupport N hN _ tailBudget.toPaperFiniteTailBudget
  let radius : ℝ≥0 := ⟨1+max H 0, by have := le_max_right H (0 : ℝ); linarith⟩
  have below : RadianAmplitudeLowFrequencyJetBudget H cropped (numbers.amplitude * radius : ℝ≥0) := low H
  obtain ⟨atOne, finiteAtOne, regAtOne⟩ := paper_tail_at_one ψ.rOut Rb H cut cropped a
    (paperWindowTailFactor ψ 8 * (4^N * Mtail)) (numbers.amplitude * radius) Mreg hH hLow hHigh
    compact.jointSmooth (fun x ξ => compact.outputSupport x x ξ) haSmooth haSupport high highFinite below regBudget
  refine ⟨compact, directions, directional, ?_, atOne, finiteAtOne, regAtOne⟩
  change RadianAmplitudeLowFrequencyJetBudget 1 cropped ((paperCutAmplitudeFactor ψ N * Mamp : ℝ≥0) * (2:ℝ))
  simpa only [max_eq_left (zero_le_one : (0:ℝ) ≤ 1), one_add_one_eq_two] using low 1

theorem paper_window_six_p2_budgets {J : Type} [Fintype J]
    (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ) (cut : SchwartzMap E ℂ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (N : ℕ) (hN : 16 ≤ N) (H : ℝ) (hH : 1 ≤ H) (Mamp Mtail Mreg MK Mlower : ℝ≥0)
    (a : E → E → ℝ)
    (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (amp : E → E → E → ℂ) (amplitude : PaperFreezingAmplitudeInput amp)
    (fullBudget : PaperAmplitudePartialBudget amp N Mamp)
    (tail : PaperTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
    (tailBudget : PaperFiniteTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) N Mtail)
    (regBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg)
    (K : E → E → ℂ) (kernel : PaperFreezingKernelInput K) (kernelBudget : CompactKernelC1Budget K MK)
    (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
    (lowerBudget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ (Mlower : ℝ≥0∞)) :
    let ψ := paperFreezingWindow outer hc Rb
    let numbers := paperP2NumbersFromPartials ψ N H Mamp Mtail Mreg MK Mlower
    let cropped := paperWindowAmplitude ψ amp
    RadianFiniteDirectionalAmplitudeBudget cropped N numbers.amplitude ∧
      RadianAmplitudeLowFrequencyJetBudget 1 cropped numbers.low ∧
      RadianFiniteSymbolBudgetOn {ξ | 1 < ‖ξ‖} (fun x ξ => cropped x x ξ - (a x ξ : ℂ)) numbers.tail ∧
      RawPrincipalLowFrequencyJetBudget Rb cut 1 a numbers.principal ∧
      CompactKernelC1Budget (paperWindowKernel ψ K) numbers.kernel ∧
      lowerCubicCoefficientSeminorm C₀ C₁ ≤ (numbers.lower : ℝ≥0∞) := by
  intro ψ numbers cropped
  obtain ⟨_, _, directional, low, _, high, reg⟩ := paper_window_symbol_inputs outer hc Rb cut hLow hHigh
    N hN H hH Mamp Mtail Mreg MK Mlower a haSmooth haSupport amp amplitude fullBudget tail tailBudget regBudget
  exact ⟨directional, low, high, reg, paperWindowKernel_c1Budget ψ K kernel.regular kernelBudget, lowerBudget⟩

theorem exists_paper_freezing_operator_gap_of_partials
    (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (Ma : ℝ) (hMa : 0 ≤ Ma) (H : ℝ) (Mamp Mtail Mreg MK : ℝ≥0) :
    ∃ G : ℝ≥0∞, G < ⊤ ∧ ∀ (a : E → E → ℝ),
      ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain →
      (∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) →
      (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) → PaperPrincipalSymbolJetBudget a Ma →
      ∀ amp : E → E → E → ℂ, PaperFreezingAmplitudeInput amp →
      PaperAmplitudePartialBudget amp radianAmplitudeRemainderBudgetOrder Mamp → 1 ≤ H →
      PaperTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) →
      PaperFiniteTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) radianAmplitudeRemainderBudgetOrder Mtail →
      RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg →
      ∀ K : E → E → ℂ, PaperFreezingKernelInput K → CompactKernelC1Budget K MK →
      ∀ κ : ℕ → SchwartzMap E ℂ, (∀ n ξ, ‖κ n ξ‖ ≤ 1) → (∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1)) →
      ∀ B : SchwartzMap E ℂ → SchwartzMap E ℂ,
      (∀ u v : SchwartzMap E ℂ, Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v)
        atTop (𝓝 (weylLebesguePairing (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v))) →
      SchwartzOrderZeroJetBound (fun u => sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u -
        radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) G G := by
  let ψ := paperFreezingWindow outer hc Rb
  let N := radianAmplitudeRemainderBudgetOrder
  have order : 16 ≤ N := by dsimp [N,radianAmplitudeRemainderBudgetOrder]; omega
  let numbers := paperP2NumbersFromPartials ψ N H Mamp Mtail Mreg MK 0
  obtain ⟨G, finite, consume⟩ := exists_paper_window_operator_gap Rb outer hc cut hCut hLow hHigh
    Ma hMa 1 le_rfl numbers.amplitude numbers.low numbers.tail numbers.principal numbers.kernel
  refine ⟨G, finite, ?_⟩
  intro a ha support hom ma amp amplitude fullBudget hH tail tailBudget regBudget K kernel kernelBudget
    κ hκBound hκLimit B representation
  obtain ⟨compact, directions, directional, low, high, far, reg⟩ := paper_window_symbol_inputs outer hc Rb cut
    hLow hHigh N order H hH Mamp Mtail Mreg MK 0 a ha support amp amplitude fullBudget tail tailBudget regBudget
  exact consume a ha support hom ma _ compact directions directional low high far reg _
    (paperWindowKernel_contDiff ψ K kernel.regular) (paperWindowKernel_support ψ K)
    (paperWindowKernel_c1Budget ψ K kernel.regular kernelBudget) κ hκBound hκLimit B
    (paperWindow_representation outer hc Rb amp K κ B representation)

end AnalysisFormalization.A03
