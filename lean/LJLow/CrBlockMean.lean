import LJLow.CrBlockCompare
import LJLow.CrVariance

/-! # Corollary 11.7. Passing the square comparison to expectations -/

open MeasureTheory Set Filter Topology
namespace LJ.Low.Index
open LJ LowStatement SPair
variable {m n ℓ β τ : ℝ} {S B : Finset Site} {G : ℕ → Ker} {R : ℕ}
local notation "U" => (frozenEnergy m n ℓ S (ι := Fin S.card))
local notation "Λ" => (voronoiUnion ℓ S)
local notation "D" => (confs Λ S.card)
local notation "w" => (fun x : Mob S.card => Real.exp (-β * U x))
local notation "avg" => (mean β Λ U)

lemma average_comparison (P : SPair m n ℓ) (E : FrozenLaw m n ℓ β S S.card)
    {ξ F : Mob S.card → Mob S.card} (hF : SmoothField ℓ S F)
    (he : ∀ x ∈ distinctTags ℓ S S.card, ξ =ᶠ[𝓝 x] F)
    {G : Ker} {γ : ℝ} (hg : P.K.Minorant G γ) (Q : Finset Plane) {A b K : ℝ}
    (h : ∀ x ∈ D, Function.Injective (atTag (S := S) ℓ x) →
      β * fieldHess U ξ x ≤ A * (β * P.dB S x) + b + K * (β * exterior P G Q β S x)) :
    β * avg (fieldHess U ξ) ≤ A * (β * meanExcess m n ℓ β S) + b + K * (β * avg (exterior P G Q β S)) := by
  have h1 := E.hessian_integrable hF he
  have h2 : IntegrableOn (fun x => (U x - crystalEnergy m n ℓ S) * w x) D :=
    by simpa only [pow_one] using E.ens.integrable_pow E.hb 1
  have h3 := (exterior_integrable P E hg Q).1
  have h4 := E.ens.integrable_exp E.hb.le
  have hi := (h2.const_mul (A*β)).add (h4.const_mul b)
  have h5 := integral_mono_ae (h1.const_mul β) (hi.add (h3.const_mul (K*β))) (by
    filter_upwards [ae_restrict_mem E.ens.measBox,ae_restrict_of_ae (ae_tags E.hl S S.card)] with x hx hi
    have h6 := mul_le_mul_of_nonneg_right (h x hx hi) (Real.exp_pos (-β * U x)).le
    simpa only [delta_eq,add_mul,mul_assoc,Pi.add_apply] using h6)
  simp only [Pi.add_apply] at h5
  have hi' : IntegrableOn (fun x => A*β * ((U x - crystalEnergy m n ℓ S) * w x) + b * w x) D := hi
  rw [integral_const_mul,integral_add hi' (h3.const_mul _)] at h5
  rw [integral_add (h2.const_mul _) (h4.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at h5
  have hz := E.ens.integral_pos E.hb.le
  have h6 := div_le_div_of_nonneg_right h5 hz.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hz.ne',mul_div_assoc,mul_div_assoc,mul_div_assoc,
    mul_assoc,mul_assoc K] at h6
  exact h6

private lemma combine {ε a K N b c d δ e H : ℝ} (hε : 15*a ≤ ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (hK : 0 ≤ K) (hn : 0 ≤ N) (h : H ≤ (2+5*a)*δ + a*N + K*e)
    (hδ : δ - N ≤ a*N + b) (he : e ≤ a/(K+1)*N + c) (hd : (2+5*a)*b + K*c ≤ d) :
    H ≤ (2+ε)*N + d := by
  have hk : K*(a/(K+1)) ≤ a := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hm : (2+5*a)*(1+a)+a+K*(a/(K+1)) ≤ 2+ε := by nlinarith
  linarith only [h,hd,mul_le_mul_of_nonneg_left hδ (show 0 ≤ 2+5*a by positivity),
    mul_le_mul_of_nonneg_left he hK,mul_le_mul_of_nonneg_right hm hn]

theorem sharp_of_blocks (P : SPair m n ℓ) (H : P.K.RootSequence G)
    (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) (ha : ℓ ≤ Gen.spacing m n)
    (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1)
    (ht : 0 < τ) (ht' : τ ≤ 1/100) {θ₀ θ₁ : ℝ → ℝ} (hθ : Cutoffs θ₀ θ₁)
    (hc : ∀ Y z Φ, IsPattern ℓ τ R Y z Φ → patField θ₀ θ₁ B ℓ τ R Y z = patVal θ₀ θ₁ B ℓ τ R Y Φ)
    {Cψ : ℝ} (hu : TiltUpper P G) (hv : InteriorComparison P G B R τ θ₀ θ₁ Cψ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∃ r C : ℝ, 0 ≤ C ∧ ∀ S : Finset Site, S.Nonempty →
    ∀ ψ, WallCut ℓ Cψ S ψ →
      let U₀ : Mob S.card → ℝ := frozenEnergy m n ℓ S
      let ξ : Mob S.card → Mob S.card := crField θ₀ θ₁ ψ B ℓ τ R S
      β * mean β (voronoiUnion ℓ S) U₀ (fieldHess U₀ ξ) ≤
        (2 + ε) * S.card + C * (boundary ℓ r S).card := by
  let a := min 1 (ε/15)
  have h0 : 0 < a := lt_min one_pos (by positivity)
  have h1 : 15*a ≤ ε := by linarith [show a ≤ ε/15 from min_le_right _ _]
  obtain ⟨K,hK,h⟩ := pointwise_of_interiors P H hn hm hl hR hB hr hs ht ht' hθ hv h0
  have hex := exterior_mean P H hn hm hl ha hu (show 0 < a/(K+1) by positivity)
  obtain ⟨i,hi,hx⟩ := (h.and hex).exists
  filter_upwards [eventually_gt_atTop 0,hi,hx,frozen_mean_boundary hn hm hl ha h0] with b hb hi' hx' hm'
  obtain ⟨r,C,hC,h2⟩ := hx'
  obtain ⟨s,L,hL,h3⟩ := hm'
  refine ⟨max s r,(2+5*a)*L + K*C,by positivity,fun S hS ψ hw => ?_⟩
  obtain ⟨Q,hQ,h4⟩ := h2 S hS
  obtain ⟨F,hF,hf⟩ := smooth_extension hl ht ht' hθ hw hc S.card
  have h5 := average_comparison P (frozenLaw hn hm hl ha hb hS) hF hf (H.minor i) Q
    (fun x hy hin => hi' S hS ψ hw x hy hin Q hQ)
  refine combine h1 h0 (min_le_left _ _) hK (Nat.cast_nonneg _) h5 (abs_le.mp (h3 S hS)).2 h4 ?_
  rw [add_mul ((2+5*a)*L) (K*C),mul_assoc _ L,mul_assoc K C]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (boundary_mono ℓ (le_max_left _ _) S) hL) (by positivity)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (boundary_mono ℓ (le_max_right _ _) S) hC) hK)


/-- Two open estimates on a common sequence of Fourier roots. The first
is independent of the vector field. The second is deterministic. -/
def BlockEstimates : Prop :=
  ∀ m n ℓ : ℝ, 2 < n → n < m → 0 < ℓ → ℓ ≤ Gen.spacing m n →
  ∃ (P : SPair m n ℓ) (G : ℕ → Ker), P.K.RootSequence G ∧ TiltUpper P G ∧
  ∀ B : Finset Site, B.Nonempty → (∀ v ∈ B, rot60 v ∈ B) →
  ∀ R : ℕ, 2 ≤ R → (∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) →
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
  ∀ θ₀ θ₁ : ℝ → ℝ, Cutoffs θ₀ θ₁ → ∀ Cψ : ℝ, InteriorComparison P G B R τ θ₀ θ₁ Cψ

theorem hessian_of_blocks (h : BlockEstimates) : HessianEstimate := by
  intro m n ℓ hn hm hl ha B hB hr R hR hs
  obtain ⟨P,G,H,hu,hv⟩ := h m n ℓ hn hm hl ha
  obtain ⟨t,ht,h1⟩ := hv B hB hr R hR hs
  have hR' : 1 ≤ R := by omega
  obtain ⟨s,hp,h2⟩ := patternChoice hR'
  refine ⟨min t (min s (1/100)),lt_min ht (lt_min hp (by norm_num)),?_⟩
  intro τ hτ hτ' θ₀ θ₁ hθ Cψ ε he
  obtain ⟨h3,h4⟩ := le_min_iff.mp hτ'
  obtain ⟨h5,h6⟩ := le_min_iff.mp h4
  exact sharp_of_blocks P H hn hm hl ha hR' hB hr hs hτ h6 hθ
    (h2 _ _ hl hτ h5 B hr θ₀ θ₁) hu (h1 _ hτ h3 _ _ hθ Cψ) he

theorem criterion_of_blocks (h : BlockEstimates) : Criterion :=
  criterion_of_hessian (hessian_of_blocks h)

end LJ.Low.Index
