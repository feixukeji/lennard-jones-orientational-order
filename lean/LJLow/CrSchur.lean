import LJLow.CrPairHess
import LJLow.CrCharge
import LJLow.CrOccupancy

/-! # Section 11.5. Absolute bounds for the Hessian on active labels

Separate the nonhexagonal particles before applying the packing bound.
The remaining estimate is uniform over restrictions of the displacement.
-/

open MeasureTheory Set Filter Topology
namespace LJ.Low
open LJ LowStatement

variable {N R : ℕ} {m n ℓ τ : ℝ} {B S : Finset Site} {x u : Mob N}

noncomputable def sqLength (u : Mob N) : ℝ := ∑ i, ‖u i‖ ^ 2
lemma sqLength_nonneg (u : Mob N) : 0 ≤ sqLength u := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The displacement vanishes unless the moving particle is isolated. -/
def IsolatedMotion (ℓ : ℝ) (x u : Mob N) : Prop :=
  ∀ i, u i ≠ 0 → ∀ j, i ≠ j → 8 / 10 * ℓ ≤ ‖x i - x j‖

lemma isolated_field {θ₀ θ₁ : ℝ → ℝ} {ψ : Plane → ℝ} (hi : Function.Injective x) :
    IsolatedMotion ℓ x (crField θ₀ θ₁ ψ B ℓ τ R S x) := by
  intro i hu j hne
  rw [norm_sub_rev]
  exact le_of_not_gt fun hd => hu (crField_close (Or.inl ⟨j,rfl⟩) (hi.ne (Ne.symm hne)) hd.le)

lemma field_length (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hR : 1 ≤ R) (hB : B.Nonempty) (hr : ∀ v ∈ B, rot60 v ∈ B)
    (hs : ∀ v, fieldKer B v ≠ 0 → hexLen v ≤ R - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, 0 < τ → τ ≤ 1/100 →
    ∀ θ₀ θ₁, Cutoffs θ₀ θ₁ → ∀ Cψ S ψ, WallCut ℓ Cψ S ψ → ∀ x : Mob S.card,
      Function.Injective (atTag (S := S) ℓ x) →
      sqLength (crField θ₀ θ₁ ψ B ℓ τ R S x) ≤ C * (frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) := by
  obtain ⟨_,C,_,hc,he⟩ := local_field_energy P hl hR hB hr hs
  obtain ⟨G,hG,_,hg,hr',_⟩ := P.exists_G one_pos
  refine ⟨2*C,by positivity,?_⟩
  intro τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw x hi
  obtain ⟨W,hW,h⟩ := he τ ht ht' θ₀ θ₁ hθ Cψ S ψ hw _ x (mobile_inj hi) Finset.univ
  obtain ⟨Γ,_,_,_,ha⟩ := P.k1_frozen hn hm hl (S := S) (x := x) hi G hr' hG hg
  have h1 := ha W fun p hp => by
    have hY : SPair.frY ℓ S x = frozenConf ℓ S x := tag_range ℓ S x
    rw [hY]; exact (hW _ hp).1
  have h2 : 0 ≤ ∫ z, Γ z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hd : P.dB S x = frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S := by
    unfold SPair.dB
    rw [Fintype.card_fin,sub_self,mul_zero,sub_zero]; rfl
  rw [hd] at h1
  refine h.trans ?_
  rw [mul_comm 2 C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

private lemma mobile_cost (hn : 2 < n) (hl : 0 < ℓ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (x u : Mob N) (M : ℝ) (A : Finset (Fin N)),
      Separated (8/10*ℓ) x Aᶜ → IsolatedMotion ℓ x u → (∀ i, ‖u i‖ ≤ M) →
      ∑ i, ∑ j, dcy n (x i - x j) * ‖u i‖ ^ 2 ≤
        K * (sqLength u + M ^ 2 * A.card) := by
  classical
  obtain ⟨K,hk,h⟩ := sep_dcy (show 0 < 8/10 * ℓ by positivity) hn
  refine ⟨K,hk,fun N x u M A hi hu hM => ?_⟩
  let T := Finset.univ.filter fun i => u i ≠ 0
  let f := fun i j => dcy n (x i - x j) * ‖u i‖ ^ 2
  have hg : ∀ i, ∑ j ∈ Aᶜ, f i j ≤ K * ‖u i‖ ^ 2 := by
    intro i
    unfold f
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h _ x _ hi) (sq_nonneg _)
  have hb : ∀ j, ∑ i, f i j ≤ K * M ^ 2 := by
    intro j
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by
      have hz : u i = 0 := by_contra fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      simp [f,hz])]
    have hs := h T x (x j) (fun i hi k _ hne => hu i (Finset.mem_filter.mp hi).2 k hne)
    refine le_trans (b := ∑ i ∈ T, dcy n (x j - x i) * M ^ 2) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      unfold f
      rw [dcy_sub_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM i) 2) (dcy_pos _ _).le
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  change ∑ i, ∑ j, f i j ≤ _
  simp_rw [← Finset.sum_add_sum_compl A (fun j => f _ j)]
  rw [Finset.sum_add_distrib, Finset.sum_comm (t := A)]
  refine (add_le_add (Finset.sum_le_sum (fun j _ => hb j)) (Finset.sum_le_sum (fun i _ => hg i))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  unfold sqLength; ring

theorem hessian_schur_core (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Site) (N : ℕ) (x u : Mob N) (M : ℝ) (T : Finset (Fin N)),
    x ∈ confs (voronoiUnion ℓ S) N → Separated (8/10*ℓ) x Tᶜ →
    IsolatedMotion ℓ x u → (∀ i, ‖u i‖ ≤ M) →
    |frozenPairHess m n ℓ S x u| ≤ C * (sqLength u + M ^ 2 * T.card) := by
  classical
  obtain ⟨K,hk,hK⟩ := mobile_cost hn hl
  obtain ⟨D,hD,hd⟩ := exists_dcy_bound hl hn
  obtain ⟨A,ha,hA⟩ := HV_bound hn hm (half_pos hl)
  refine ⟨8*A*K + 4*A*D,by positivity,?_⟩
  intro S N x u M T hx hi hu hM
  let f := fun i j => dcy n (x i - x j) * ‖u i‖ ^ 2
  let q := fun i j => bf (HV m n (x i - x j)) (u i - u j) (u i - u j)
  have hp : ∀ i j, |q i j| ≤ 8 * A * (f i j + f j i) := by
    intro i j
    unfold f
    rw [dcy_sub_comm n (x j) (x i)]
    have hn' := (dcy_pos n (x i - x j)).le
    by_cases he : u i = u j
    · simp only [q,he,sub_self,bf_zero_left,abs_zero]; positivity
    have hs : ℓ/2 ≤ ‖x i - x j‖ := by
      have hne : i ≠ j := fun h => he (congrArg u h)
      by_cases hui : u i = 0
      · have huj : u j ≠ 0 := fun h => he (hui.trans h.symm)
        rw [norm_sub_rev]; linarith [hu j huj i (Ne.symm hne)]
      · linarith [hu i hui j hne]
    refine (bf_le (hA _ hs) _).trans ?_
    have h1 : ‖u i - u j‖ ^ 2 ≤ 2 * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i) (u j)) 2,sq_nonneg (‖u i‖ - ‖u j‖)]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hn')]
  let b := sqLength u + M ^ 2 * T.card
  have hm' : |∑ i, ∑ j, q i j| ≤ 16 * A * K * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hp i j)).trans ?_)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
    rw [h1]
    have h2 : ∑ i, ∑ j, f i j ≤ K * b := hK N x u M T hi hu hM
    linarith only [mul_le_mul_of_nonneg_left h2 ha]
  let y := fun i (p : {p : Site // p ∉ S}) => x i - triPoint ℓ p.1
  have ho : ∀ i, |∑' p, bf (HV m n (y i p)) (u i) (u i)| ≤ 4 * A * D * ‖u i‖ ^ 2 := by
    intro i
    have hs : Summable fun p => dcy n (y i p) := (summable_dcy hl hn (x i)).subtype _
    have hc := (hs.mul_left (4*A)).mul_right (‖u i‖ ^ 2)
    have hb : ∀ p, ‖bf (HV m n (y i p)) (u i) (u i)‖ ≤ 4*A*dcy n (y i p) * ‖u i‖ ^ 2 := by
      intro p
      rw [Real.norm_eq_abs,mul_assoc 4 A]
      exact bf_le (hA _ (frozen_gap hl (hx i) p.2)) _
    have h1 := (Summable.of_norm_bounded hc hb).norm
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm h1).trans ((h1.tsum_le_tsum hb hc).trans ?_)
    rw [tsum_mul_right,tsum_mul_left]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Summable.tsum_subtype_le _ {p : Site | p ∉ S} (fun _ => (dcy_pos _ _).le)
        (summable_dcy hl hn (x i))).trans (hd _)) (by positivity)) (sq_nonneg _)
  unfold frozenPairHess
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 1/2))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ho i))).trans ?_
  rw [← Finset.mul_sum]
  have h1 : sqLength u ≤ b := le_add_of_nonneg_right (by positivity)
  change _ + 4*A*D * sqLength u ≤ _ * b
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*A*D by positivity)]

theorem hessian_schur (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Site) (N : ℕ) (x u : Mob N) (M : ℝ),
    x ∈ confs (voronoiUnion ℓ S) N → Function.Injective (atTag (S := S) ℓ x) →
    IsolatedMotion ℓ x u → (∀ i, ‖u i‖ ≤ M) →
    |frozenPairHess m n ℓ S x u| ≤ C * (sqLength u + M ^ 2 * (offHex ℓ S x).card) := by
  obtain ⟨C,hC,h⟩ := hessian_schur_core hn hm hl
  refine ⟨C,hC,fun S N x u M hx hi hu hM => h S N x u M (offHex ℓ S x) hx ?_ hu hM⟩
  intro a ha b _ hne
  exact (show 8/10 * ℓ ≤ 9/10 * ℓ by linarith).trans
    (hex_mobile_far hl hi (Finset.mem_compl.mp ha) (j := .inl b) (fun h => hne (Sum.inl.inj h)))

end LJ.Low
