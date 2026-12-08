import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperFreezingInputBridge

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff NNReal Topology

theorem exists_paper_principal_symbol_jet_budget (a : E → E → ℝ) (Rb : ℝ)
    (ha : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0})
    (support : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) :
    ∃ Ma : ℝ, 0 ≤ Ma ∧ PaperPrincipalSymbolJetBudget a Ma := by
  classical
  let cutoff : ContDiffBump (0 : E) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let b (x ξ : E) := (1 - cutoff ξ) * a x ξ
  have hb : ContDiff ℝ ∞ (uncurry b) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 = 0
    · have hNear : ∀ᶠ q : E × E in 𝓝 p, q.2 ∈ ball (0 : E) (1/8) :=
        (continuous_snd.tendsto p).eventually (isOpen_ball.mem_nhds (by rw [hp]; simp))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hNear] with q hq
      change (1 - cutoff q.2) * a q.1 q.2 = 0
      rw [cutoff.one_of_mem_closedBall (ball_subset_closedBall hq), sub_self, zero_mul]
    · have hOpen : IsOpen {q : E × E | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      exact (contDiffAt_const.sub (cutoff.contDiff.comp contDiff_snd).contDiffAt).mul
        (ha.contDiffAt (hOpen.mem_nhds hp))
  let swap (p : E × E) : E × E := (p.2, p.1)
  have swapSmooth : ContDiff ℝ ∞ swap := contDiff_snd.prodMk contDiff_fst
  let ringSet : Set E := closedBall 0 2 ∩ {ξ | (1/2 : ℝ) ≤ ‖ξ‖}
  have hring : IsCompact ringSet := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hSubset : paperPrincipalSymbolAnnulus ⊆ ringSet := by
    intro ξ hξ
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hξ.2.le, hξ.1.le⟩
  have entry (orders : Fin 17 × Fin 9) : ∃ B : ℝ≥0,
      ∀ x ξ, ξ ∈ paperPrincipalSymbolAnnulus →
      ‖iteratedFDeriv ℝ orders.2.val (fun y => iteratedFDeriv ℝ orders.1.val (a y) ξ) x‖ ≤ (B : ℝ) := by
    let mixedIn (ξ x : E) := iteratedFDeriv ℝ orders.1.val (b x) ξ
    have hInner : ContDiff ℝ ∞ (uncurry mixedIn) :=
      (smooth_right_slice_iterated_fderiv b hb orders.1.val).comp swapSmooth
    let mixed (p : E × E) := iteratedFDeriv ℝ orders.2.val (mixedIn p.2) p.1
    have hMixed : ContDiff ℝ ∞ mixed :=
      (smooth_right_slice_iterated_fderiv mixedIn hInner orders.2.val).comp swapSmooth
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : E) Rb).prod hring).exists_bound_of_continuousOn
      hMixed.continuous.continuousOn
    refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
    intro x ξ hξ
    by_cases hx : x ∈ closedBall (0 : E) Rb
    · have hed (y : E) : b y =ᶠ[𝓝 ξ] a y := by
        have hOpen : IsOpen {η : E | (1/4 : ℝ) < ‖η‖} := isOpen_lt continuous_const continuous_norm
        have hξ' : (1/4 : ℝ) < ‖ξ‖ := lt_trans (by norm_num) hξ.1
        filter_upwards [hOpen.mem_nhds hξ'] with η hη
        have out : cutoff.rOut ≤ dist η 0 := by simpa only [dist_zero_right] using le_of_lt hη
        simp only [b, cutoff.zero_of_le_dist out, sub_zero, one_mul]
      have eq : (fun y => iteratedFDeriv ℝ orders.1.val (a y) ξ) = mixedIn ξ :=
        funext fun y => ((hed y).iteratedFDeriv ℝ orders.1.val).self_of_nhds.symm
      rw [eq]
      exact (hB (x,ξ) ⟨hx, hSubset hξ⟩).trans (le_max_left _ _)
    · have eq : (fun y => iteratedFDeriv ℝ orders.1.val (a y) ξ) =ᶠ[𝓝 x] (fun _ : E => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        rw [show a y = (fun _ : E => (0 : ℝ)) from funext (fun ζ => support y ζ hy)]
        simp only [iteratedFDeriv_zero_fun, Pi.zero_apply]
      rw [(eq.iteratedFDeriv ℝ orders.2.val).self_of_nhds, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  choose bounds valid using entry
  let Ma := Finset.univ.sup bounds
  have bound : ∀ r ≤ 16, ∀ j ≤ 8, ∀ x ξ, ξ ∈ paperPrincipalSymbolAnnulus →
      ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) ξ) x‖ ≤ (Ma : ℝ) := by
    intro r hr j hj x ξ hξ
    let idx : Fin 17 × Fin 9 := (⟨r, by omega⟩, ⟨j, by omega⟩)
    have hLe : bounds idx ≤ Ma := Finset.le_sup (f := bounds) (Finset.mem_univ idx)
    exact (valid idx x ξ hξ).trans (by exact_mod_cast hLe)
  refine ⟨Ma, Ma.coe_nonneg, ⟨fun r hr j _ hj => bound r hr j hj, ?_⟩⟩
  intro r hr x ξ hξ
  simpa only [norm_iteratedFDeriv_zero] using bound r hr 0 (by decide) x ξ
    (sphere_subset_paperPrincipalSymbolAnnulus hξ)

theorem paper_tail_coordinates_of_legacy {H : ℝ} {r : E → E → ℂ}
    (tail : RadianOrderZeroSymbolTail H r) (N : ℕ) :
    PaperTailCoordinateEstimates H r ∧ ∃ M : ℝ≥0, PaperFiniteTailCoordinateBudget H r N M := by
  classical
  have mixed (m n : ℕ) : ∃ M : ℝ≥0, PaperTailMixedBound H r m n M := by
    obtain ⟨B, hB, bound⟩ := tail n m
    refine ⟨⟨B, hB⟩, fun x ξ hξ => ?_⟩
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using bound x ξ hξ)
  choose M hM using mixed
  let entries := fun (m n : ℕ) (_ : Fin m → Fin 4) (_ : Fin n → Fin 4) => M m n
  refine ⟨fun m n c d => ⟨M m n, (hM m n).coordinate c d⟩, paperTailCoordinateBudgetMax N entries, ?_⟩
  exact paper_finite_tail_coordinate_budget_of_entry_bounds entries (fun m n _ c d => (hM m n).coordinate c d)

open private along fold_ofFn tags scaled_coordinate_eq from
  AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PaperAmplitudePartials
open private scaled_amplitude_jet_of_directional_budget from
  AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAmplitudeRemainder

private theorem paper_amplitude_partial_budget_of_legacy (amp : E → E → E → ℂ) (Rx Ry : ℝ)
    (hAmp : CompactRadianTwoPointOrderOne amp Rx Ry) (N : ℕ) (M : ℝ≥0)
    (budget : RadianFiniteDirectionalAmplitudeBudget amp N M) :
    PaperAmplitudePartialBudget amp N (2 ^ N * M) := by
  intro α β ν total x y ξ
  let p : RadianParameter := (x, ξ)
  let weight := radianFrequencyWeight ξ
  let F (q : E × E × E) := amp (x + q.1) (y + q.2.1) (ξ + weight • q.2.2)
  have hF : ContDiff ℝ ∞ F := hAmp.jointSmooth.comp <|
    (contDiff_const.add contDiff_fst).prodMk ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_const.add ((contDiff_snd.comp contDiff_snd).const_smul weight)))
  have hParam : ContDiff ℝ ∞ (uncurry (radianTwoPointParameter amp)) :=
    hAmp.jointSmooth.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  let parameterSlots := tags 0 α ++ tags 2 ν
  let inputSlots := tags 1 β
  let slots := inputSlots ++ parameterSlots
  let n := parameterSlots.length
  let j := inputSlots.length
  let D (z : E) := radianScaledParameterJet (radianTwoPointParameter amp z) n p
  let I : RadianParameter →L[ℝ] E × E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod ((0 : RadianParameter →L[ℝ] E).prod
      (ContinuousLinearMap.snd ℝ E E))
  let Y : E →L[ℝ] E × E × E :=
    (ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  let paramDirs (i : Fin n) : RadianParameter :=
    let v := paperAmplitudeAxisVector (parameterSlots.get i)
    (v.1, v.2.2)
  let inputDirs (i : Fin j) : E := EuclideanSpace.single (inputSlots.get i).2 1
  have noInput (i : Fin n) : (parameterSlots.get i).1 ≠ 1 := by
    have hm := List.get_mem parameterSlots i
    simp only [parameterSlots, List.mem_append, tags, List.mem_map] at hm
    rcases hm with ⟨axis, _, he⟩ | ⟨axis, _, he⟩
    · have hslot : (0 : Fin 3) = (parameterSlots.get i).1 := congrArg Prod.fst he
      rw [← hslot]
      decide
    · have hslot : (2 : Fin 3) = (parameterSlots.get i).1 := congrArg Prod.fst he
      rw [← hslot]
      decide
  have axisNorm (slot : PaperAmplitudeAxis) (hSlot : slot.1 ≠ 1) :
      ‖((paperAmplitudeAxisVector slot).1, (paperAmplitudeAxisVector slot).2.2)‖ ≤ 1 := by
    by_cases hBase : slot.1 = 0 <;>
      simp [paperAmplitudeAxisVector, hBase, hSlot, Prod.norm_def, EuclideanSpace.norm_single]
  have hParamDirs (i : Fin n) : ‖paramDirs i‖ ≤ 1 := by
    exact axisNorm _ (noInput i)
  have hInputDirs (i : Fin j) : ‖inputDirs i‖ ≤ 1 := by simp [inputDirs, EuclideanSpace.norm_single]
  have axisFactor (slot : PaperAmplitudeAxis) (hSlot : slot.1 ≠ 1) :
      I ((paperAmplitudeAxisVector slot).1, (paperAmplitudeAxisVector slot).2.2) =
        paperAmplitudeAxisVector slot := by
    by_cases hBase : slot.1 = 0 <;> simp [I, paperAmplitudeAxisVector, hBase, hSlot]
  have paramAxes : I ∘ paramDirs = paperAmplitudeAxisVector ∘ parameterSlots.get := by
    funext i
    exact axisFactor _ (noInput i)
  have inputAxes : Y ∘ inputDirs = paperAmplitudeAxisVector ∘ inputSlots.get := by
    funext i
    have hm : inputSlots.get i ∈ β.map (Prod.mk (1 : Fin 3)) := List.get_mem inputSlots i
    obtain ⟨axis, _, he⟩ := List.mem_map.mp hm
    change Y (EuclideanSpace.single (inputSlots.get i).2 1) = paperAmplitudeAxisVector (inputSlots.get i)
    rw [← he]
    simp [Y, paperAmplitudeAxisVector]
  let evalJoint := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × E × E) ℂ (I ∘ paramDirs)
  let evalParameter := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => RadianParameter) ℂ paramDirs
  let evaluated := evalJoint ∘ iteratedFDeriv ℝ n F
  have hD : ContDiff ℝ ∞ D := by
    let stretch := ContinuousMultilinearMap.compContinuousLinearMapL (G := ℂ)
      (fun _ : Fin n => radianParameterScale weight)
    exact stretch.contDiff.comp ((smooth_right_slice_iterated_fderiv _ hParam n).comp
      (contDiff_id.prodMk contDiff_const))
  have hEvaluated : ContDiff ℝ ∞ evaluated := evalJoint.contDiff.comp (hF.iteratedFDeriv_right
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤)))
  have slice (z : E) : evaluated (Y z) = evalParameter (D (y+z)) := by
    have restr := iteratedFDeriv_affine_actual F hF I (Y z) 0 n
    rw [map_zero, add_zero] at restr
    have transform : (fun q => F (Y z + I q)) =
        (fun q => radianTwoPointParameter amp (y+z) (p + radianParameterScale weight q)) := by
      funext q
      simp [F, I, Y, p, radianTwoPointParameter, radianParameterScale, ContinuousLinearMap.prod_apply]
    have hSlice : ContDiff ℝ ∞ (radianTwoPointParameter amp (y+z)) :=
      hParam.comp (contDiff_const.prodMk contDiff_id)
    rw [transform, radian_parameter_jet_affine _ hSlice] at restr
    exact congrArg (fun jet : RadianParameterJet n ℂ => jet paramDirs) restr.symm
  have evaluateOuter : iteratedFDeriv ℝ j evaluated 0 (Y ∘ inputDirs) =
      iteratedFDeriv ℝ j D y inputDirs paramDirs := by
    have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    have chain := Y.iteratedFDeriv_comp_right hEvaluated (0 : E) hj
    rw [map_zero] at chain
    have comp := congrArg (fun jet : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ =>
      jet inputDirs) chain
    refine comp.symm.trans ?_
    have shifted : ContDiff ℝ ∞ (fun z => D (y+z)) := hD.comp (contDiff_const.add contDiff_id)
    rw [show evaluated ∘ Y = evalParameter ∘ (fun z => D (y+z)) from funext slice,
      evalParameter.iteratedFDeriv_comp_left shifted.contDiffAt hj, iteratedFDeriv_comp_add_left, add_zero]
    rfl
  have foldInner : evaluated = (parameterSlots.map paperAmplitudeAxisVector).foldr along F := by
    funext q
    change iteratedFDeriv ℝ n F q (I ∘ paramDirs) = _
    rw [paramAxes, ← fold_ofFn F hF, ← List.map_ofFn parameterSlots.get paperAmplitudeAxisVector,
      List.ofFn_get]
  have foldAll : iteratedFDeriv ℝ slots.length F 0 (paperAmplitudeAxisVector ∘ slots.get) =
      iteratedFDeriv ℝ j D y inputDirs paramDirs := by
    have mapInput : inputSlots.map paperAmplitudeAxisVector = List.ofFn (Y ∘ inputDirs) := by
      rw [inputAxes, ← List.map_ofFn, List.ofFn_get]
    rw [← fold_ofFn F hF, ← List.map_ofFn slots.get paperAmplitudeAxisVector, List.ofFn_get]
    change (((inputSlots ++ parameterSlots).map paperAmplitudeAxisVector).foldr along F) 0 = _
    rw [List.map_append, List.foldr_append, ← foldInner, mapInput, fold_ofFn _ hEvaluated, evaluateOuter]
  have perm : (List.ofFn slots.get).Perm (tags 0 α ++ (tags 1 β ++ tags 2 ν)) := by
    rw [List.ofFn_get]
    simpa only [slots, inputSlots, parameterSlots, List.append_assoc] using
      (List.perm_append_comm : (tags 1 β ++ tags 0 α).Perm (tags 0 α ++ tags 1 β)).append_right (tags 2 ν)
  have evalScaled := scaled_coordinate_eq amp hAmp.jointSmooth slots.length x y ξ slots.get α β ν perm
  change iteratedFDeriv ℝ slots.length F 0 (paperAmplitudeAxisVector ∘ slots.get) = _ at evalScaled
  rw [foldAll] at evalScaled
  have order : n + j ≤ N := by
    simp only [n, j, parameterSlots, inputSlots, tags, List.length_append, List.length_map]
    omega
  have norm_le {k : ℕ} {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (jet : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) V) (v : Fin k → X)
      (hv : ∀ i, ‖v i‖ ≤ 1) : ‖jet v‖ ≤ ‖jet‖ :=
    (jet.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hv i)))
  have evaluatedBound := (norm_le ((iteratedFDeriv ℝ j D y) inputDirs) paramDirs hParamDirs).trans
    (norm_le (iteratedFDeriv ℝ j D y) inputDirs hInputDirs)
  rw [evalScaled, norm_smul, Real.norm_of_nonneg (by positivity)] at evaluatedBound
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine evaluatedBound.trans ((scaled_amplitude_jet_of_directional_budget amp Rx Ry hAmp N M budget
    n j order p y).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≤ N)) M.coe_nonneg)
    (radian_frequency_weight_pos ξ).le

theorem paper_amplitude_partials_of_legacy (amp : E → E → E → ℂ) (Rx Ry : ℝ)
    (hAmp : CompactRadianTwoPointOrderOne amp Rx Ry) (directions : RadianOrdinaryDirectionalAmplitudeBounds amp) :
    PaperAmplitudePartialEstimates amp ∧ ∀ N : ℕ, ∃ M : ℝ≥0, PaperAmplitudePartialBudget amp N M := by
  have finite (N : ℕ) : ∃ M : ℝ≥0, PaperAmplitudePartialBudget amp N M := by
    obtain ⟨M, hM, budget⟩ := exists_finite_directional_amplitude_budget amp directions N
    exact ⟨_, paper_amplitude_partial_budget_of_legacy amp Rx Ry hAmp N ⟨M, hM⟩ budget⟩
  refine ⟨?_, finite⟩
  intro α β ν
  obtain ⟨bound, valid⟩ := finite (α.length + β.length + ν.length)
  exact ⟨bound, valid α β ν le_rfl⟩

end AnalysisFormalization.A03
