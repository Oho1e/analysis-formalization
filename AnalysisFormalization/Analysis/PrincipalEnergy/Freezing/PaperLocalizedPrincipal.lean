import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformLocalPrincipalSymbolData
import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.ClassicalLeftSymbolRemainder








set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A03

open Function Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff Topology

open private order_one_iteratedFDeriv_scale from
  AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.FrozenOrderOneSchwartzAction


def paperLocalizedPrincipal (θ : SchwartzMap E ℝ) (raw : E → E → ℝ) (x ξ : E) : ℝ :=
  θ x ^ 2 * raw x ξ

variable (θ : SchwartzMap E ℝ) {raw : E → E → ℝ}

/-- The complex representative used in the diagonal remainder. -/
@[simp] theorem paperLocalizedPrincipal_ofReal (raw : E → E → ℝ) (x ξ : E) :
    (paperLocalizedPrincipal θ raw x ξ : ℂ) = (θ x : ℂ) ^ 2 * (raw x ξ : ℂ) := by
  simp only [paperLocalizedPrincipal, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The complex-valued punctured smoothness field consumed by P2. -/
theorem paperLocalizedPrincipal_puncturedSmooth
    (h : ContDiffOn ℝ ∞ (uncurry raw) radianPuncturedSymbolDomain) :
    ContDiffOn ℝ ∞ (fun p : E × E => (paperLocalizedPrincipal θ raw p.1 p.2 : ℂ))
      radianPuncturedSymbolDomain :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (((θ.smooth'.comp contDiff_fst).pow 2).contDiffOn.mul h)

theorem paperLocalizedPrincipal_tsupport_subset (raw : E → E → ℝ) (ξ : E) :
    tsupport (fun x => paperLocalizedPrincipal θ raw x ξ) ⊆ tsupport (θ : E → ℝ) := by
  simpa only [paperLocalizedPrincipal, pow_two, mul_assoc] using
    (tsupport_mul_subset_left (f := (θ : E → ℝ)) (g := fun x => θ x * raw x ξ))

theorem paperLocalizedPrincipal_zero_outside (raw : E → E → ℝ) {Rb : ℝ}
    (hRb : tsupport (θ : E → ℝ) ⊆ closedBall 0 Rb) :
    ∀ x ξ, x ∉ closedBall 0 Rb → paperLocalizedPrincipal θ raw x ξ = 0 := fun _ ξ hx =>
  image_eq_zero_of_notMem_tsupport (f := fun z => paperLocalizedPrincipal θ raw z ξ)
    (fun hs => hx (hRb (paperLocalizedPrincipal_tsupport_subset θ raw ξ hs)))

/-- A compact cutoff determines one radius before the raw symbol is chosen. -/
theorem exists_paperLocalizedPrincipal_support_radius (hc : HasCompactSupport (θ : E → ℝ)) :
    ∃ Rb : ℝ, 0 < Rb ∧ tsupport (θ : E → ℝ) ⊆ closedBall 0 Rb ∧
      ∀ (a : E → E → ℝ) x ξ, x ∉ closedBall 0 Rb → paperLocalizedPrincipal θ a x ξ = 0 := by
  obtain ⟨Rb, hpos, hRb⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 (0 : E)
  exact ⟨Rb, hpos, hRb, fun a => paperLocalizedPrincipal_zero_outside θ a hRb⟩

theorem paperLocalizedPrincipal_odd (h : ∀ x ξ, raw x (-ξ) = -raw x ξ) (x ξ : E) :
    paperLocalizedPrincipal θ raw x (-ξ) = -paperLocalizedPrincipal θ raw x ξ := by
  simp only [paperLocalizedPrincipal, h, mul_neg]

theorem paperLocalizedPrincipal_positiveHom
    (h : ∀ t : ℝ, 0 < t → ∀ x ξ, raw x (t • ξ) = t * raw x ξ) (t : ℝ) (ht : 0 < t) (x ξ : E) :
    paperLocalizedPrincipal θ raw x (t • ξ) = t * paperLocalizedPrincipal θ raw x ξ := by
  rw [paperLocalizedPrincipal, paperLocalizedPrincipal, h t ht]
  ring

/-- Exact agreement at a point, including zero values of the raw symbol. -/
theorem paperLocalizedPrincipal_eq_raw_iff (raw : E → E → ℝ) (x ξ : E) :
    paperLocalizedPrincipal θ raw x ξ = raw x ξ ↔ θ x ^ 2 = 1 ∨ raw x ξ = 0 := by
  by_cases hz : raw x ξ = 0
  · simp [paperLocalizedPrincipal, hz]
  · simp only [paperLocalizedPrincipal, mul_eq_right₀ hz, hz, or_false]

/-- Two extensions give the same localized symbol exactly when they agree wherever the cutoff is nonzero. -/
theorem paperLocalizedPrincipal_eq_iff (a b : E → E → ℝ) :
    paperLocalizedPrincipal θ a = paperLocalizedPrincipal θ b ↔ ∀ x, θ x ≠ 0 → a x = b x := by
  constructor
  · intro h x hx
    funext ξ
    exact mul_left_cancel₀ (pow_ne_zero 2 hx) (congrFun (congrFun h x) ξ)
  · intro h
    funext x ξ
    by_cases hx : θ x = 0
    · simp [paperLocalizedPrincipal, hx]
    · simp only [paperLocalizedPrincipal, h x hx]

/-- All spatial orders through eight, including zero, on the fixed frequency annulus. -/
def PaperPrincipalAnnulusJetBudgetOn (K : Set E) (raw : E → E → ℝ) (M : ℝ) : Prop :=
  ∀ r : ℕ, r ≤ 16 → ∀ j : ℕ, j ≤ 8 → ∀ x ∈ K, ∀ ξ ∈ paperPrincipalSymbolAnnulus,
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (raw y) ξ) x‖ ≤ M

private def principalWindowSquare (θ : SchwartzMap E ℝ) : SchwartzMap E ℝ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) θ.hasTemperateGrowth θ

/-- Binomial Leibniz factor for the square of the fixed window through spatial order eight. -/
def paperLocalizedPrincipalJetFactor (θ : SchwartzMap E ℝ) : ℝ :=
  ∑ i ∈ Finset.range 9, ((8 : ℕ).choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i (principalWindowSquare θ)

theorem paperLocalizedPrincipalJetFactor_nonneg : 0 ≤ paperLocalizedPrincipalJetFactor θ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

private theorem real_frequency_jet_contDiffAt {p : E × E}
    (h : ContDiffAt ℝ ∞ (uncurry raw) p) (r : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × E => iteratedFDeriv ℝ r (raw q.1) q.2) p := by
  induction r with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p h
  | succ r ih =>
    let J (q : E × E) (η : E) := iteratedFDeriv ℝ r (raw q.1) η
    have joint : ContDiffAt ℝ ∞ (uncurry J) (p, p.2) :=
      ih.comp (p, p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ ∞ (fun q : E × E => fderiv ℝ (J q) q.2) p := joint.fderiv contDiffAt_snd (by simp)
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) ℝ
    exact curry.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hd

/-- The P2 numerical budget only reads raw mixed jets on the spatial support of the window.
Frequency differentiation leaves the window untouched, including at frequency order zero. -/
theorem paperLocalizedPrincipal_jetBudget {M : ℝ} (hM : 0 ≤ M)
    (hSmooth : ContDiffOn ℝ ∞ (uncurry raw) radianPuncturedSymbolDomain)
    (jets : PaperPrincipalAnnulusJetBudgetOn (tsupport (θ : E → ℝ)) raw M) :
    PaperPrincipalSymbolJetBudget (paperLocalizedPrincipal θ raw) (paperLocalizedPrincipalJetFactor θ * M) := by
  have bound (r : ℕ) (hr : r ≤ 16) (j : ℕ) (hj : j ≤ 8) (x ξ : E) (hξ : ξ ∈ paperPrincipalSymbolAnnulus) :
      ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (paperLocalizedPrincipal θ raw y) ξ) x‖ ≤
        paperLocalizedPrincipalJetFactor θ * M := by
    have hs : ∀ y : E, ContDiffAt ℝ ∞ (uncurry raw) (y, ξ) := by
      intro y
      have hne : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hξ.1)
      exact hSmooth.contDiffAt ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨mem_univ y, hne⟩)
    let q := principalWindowSquare θ
    let J (y : E) := iteratedFDeriv ℝ r (raw y) ξ
    have hJ : ContDiff ℝ ∞ J := contDiff_iff_contDiffAt.mpr fun y =>
      (real_frequency_jet_contDiffAt (hs y) r).comp y (contDiffAt_id.prodMk contDiffAt_const)
    have pull : (fun y => iteratedFDeriv ℝ r (paperLocalizedPrincipal θ raw y) ξ) = fun y => q y • J y := by
      funext y
      have hfreq : ContDiffAt ℝ r (raw y) ξ :=
        ((hs y).comp ξ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
      change iteratedFDeriv ℝ r (fun η => θ y ^ 2 * raw y η) ξ =
        (θ y * θ y) • iteratedFDeriv ℝ r (raw y) ξ
      rw [pow_two]
      exact iteratedFDeriv_const_smul_apply' (a := θ y * θ y) hfreq
    rw [pull]
    by_cases hx : x ∈ tsupport (θ : E → ℝ)
    · apply (norm_iteratedFDeriv_smul_le q.smooth' hJ x (n := j) (by exact_mod_cast le_top)).trans
      rw [paperLocalizedPrincipalJetFactor, Finset.sum_mul]
      apply le_trans (Finset.sum_le_sum (g := fun i =>
        ((8 : ℕ).choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i q * M) fun i _ => ?_)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj)) fun i _ _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) hM
      · exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.choose_le_choose i hj)
          (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q i x) (norm_nonneg _) (Nat.cast_nonneg _))
          (jets r hr (j-i) ((Nat.sub_le _ _).trans hj) x hx ξ hξ) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    · have vanishes : (fun y => q y • J y) =ᶠ[𝓝 x] (fun _ : E => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        change (θ y * θ y) • J y = 0
        change θ y = 0 at hy
        simp only [hy, zero_mul, zero_smul]
      rw [(vanishes.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      exact mul_nonneg (paperLocalizedPrincipalJetFactor_nonneg θ) hM
  refine ⟨fun r hr j _ hj x ξ hξ => bound r hr j hj x ξ hξ, ?_⟩
  intro r hr x ξ hξ
  simpa only [norm_iteratedFDeriv_zero] using
    bound r hr 0 (Nat.zero_le _) x ξ (sphere_subset_paperPrincipalSymbolAnnulus hξ)

/-- Positive degree-one homogeneity recovers the missing pure frequency jets on the annulus
from the unit-sphere part of the original P2 budget. -/
theorem PaperPrincipalSymbolJetBudget.toAnnulusJetBudgetOn {M : ℝ}
    (jets : PaperPrincipalSymbolJetBudget raw M) (hM : 0 ≤ M)
    (hSmooth : ContDiffOn ℝ ∞ (uncurry raw) radianPuncturedSymbolDomain)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, raw x (t • ξ) = t * raw x ξ) (K : Set E) :
    PaperPrincipalAnnulusJetBudgetOn K raw ((2 : ℝ)^15 * M) := by
  intro r hr j hj x _ ξ hξ
  cases j with
  | succ j =>
    exact (jets.1 r hr _ (Nat.succ_pos _) hj x ξ hξ).trans (le_mul_of_one_le_left hM (by norm_num))
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    let s := ‖ξ‖
    have half : 1 / 2 < s := hξ.1
    have hs : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans half
    let u := s⁻¹ • ξ
    have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hs)
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    have hback : s • u = ξ := smul_inv_smul₀ hs.ne' ξ
    have hSlice : ContDiffOn ℝ ∞ (raw x) {η | η ≠ 0} :=
      hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun η hη => ⟨mem_univ _, hη⟩)
    have scale (n : ℕ) := order_one_iteratedFDeriv_scale (raw x) hSlice
      (fun t ht => hHom t ht x) s hs u hu0 n
    have sphereBound := jets.2 r hr x u (mem_sphere_zero_iff_norm.mpr hu)
    cases r with
    | zero =>
      have identity := scale 0
      rw [hback, pow_zero, one_mul] at identity
      rw [identity]
      exact mul_le_mul (hξ.2.le.trans (by norm_num : (2 : ℝ) ≤ 2^15)) sphereBound (norm_nonneg _) (by positivity)
    | succ n =>
      let A := ‖iteratedFDeriv ℝ (n+1) (raw x) ξ‖
      let B := ‖iteratedFDeriv ℝ (n+1) (raw x) u‖
      have identity := scale (n+1)
      rw [hback] at identity
      have cancel : s ^ n * A = B := by
        apply mul_left_cancel₀ hs.ne'
        calc
          s * (s ^ n * A) = s ^ (n+1) * A := by ring
          _ = s * B := identity
      have recover : A = s⁻¹ ^ n * B := by
        rw [← cancel, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul]
      have hinv : s⁻¹ ≤ 2 := (inv_le_comm₀ hs (by norm_num)).mpr (by simpa only [one_div] using half.le)
      have factor : s⁻¹ ^ n ≤ (2 : ℝ)^15 := (pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hinv n).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      exact recover.le.trans (mul_le_mul factor sphereBound (norm_nonneg _) (by positivity))

/-- Direct transfer from the original sphere/annulus P2 budget of the raw symbol. -/
theorem PaperPrincipalSymbolJetBudget.localized {M : ℝ} (jets : PaperPrincipalSymbolJetBudget raw M)
    (hM : 0 ≤ M) (hSmooth : ContDiffOn ℝ ∞ (uncurry raw) radianPuncturedSymbolDomain)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, raw x (t • ξ) = t * raw x ξ) :
    PaperPrincipalSymbolJetBudget (paperLocalizedPrincipal θ raw)
      (paperLocalizedPrincipalJetFactor θ * ((2 : ℝ)^15 * M)) :=
  paperLocalizedPrincipal_jetBudget θ (mul_nonneg (by norm_num) hM) hSmooth
    (jets.toAnnulusJetBudgetOn hM hSmooth hHom _)

end AnalysisFormalization.A03
